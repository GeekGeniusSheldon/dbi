#!/usr/bin/env python3
"""Build a self-contained DBI 921 NRO with translation.bin appended to the NRO file.

The NRO executable/data/BSS layout is not changed. The translation table is appended
after the existing NRO/ASET payload with a 16-byte footer. On first SD file access,
the injected loader reads sdmc:/switch/DBI/DBI.nro itself, locates the footer and
publishes a pointer to the embedded DBITRNS table.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import struct
import sys
from pathlib import Path


FOOTER_MAGIC = int.from_bytes(b"DBIEMB01", "little")
FOOTER_SIZE = 16
SELF_PATH = b"sdmc:/switch/DBI/DBI.nro"


def u32(data: bytes | bytearray, offset: int) -> int:
    return struct.unpack_from("<I", data, offset)[0]


def validate_translation(blob: bytes) -> dict:
    if len(blob) < 32 or blob[:8] != b"DBITRNS\0":
        raise ValueError("translation.bin 的 DBITRNS 文件头无效")

    version, count, stride, ru_off, tr_off, glyph_off = struct.unpack_from("<6I", blob, 8)
    if version != 3:
        raise ValueError(f"只支持 DBITRNS v3，当前是 v{version}")
    if count <= 0 or stride <= 4 or ru_off < 4 or tr_off <= ru_off or tr_off >= stride:
        raise ValueError("翻译表头字段异常")

    entries_end = 32 + count * stride
    if entries_end + 4 > len(blob):
        raise ValueError("翻译表条目区被截断")

    buckets = u32(blob, entries_end)
    if buckets == 0 or buckets & (buckets - 1):
        raise ValueError("v3 哈希桶数不是有效的 2 的幂")
    index_end = entries_end + 4 + 8 * buckets
    if index_end > len(blob):
        raise ValueError("v3 哈希索引被截断")

    if glyph_off == 0:
        if index_end != len(blob):
            raise ValueError(
                f"无字形区的翻译表长度不匹配：预期 {index_end}，实际 {len(blob)}"
            )
    elif glyph_off < index_end or glyph_off % 8 or glyph_off + 8 > len(blob):
        raise ValueError("字形区偏移无效")

    values = []
    for i in range(count):
        off = 32 + i * stride
        ru_len, tr_len = struct.unpack_from("<HH", blob, off)
        if ru_len > tr_off - ru_off or tr_len > stride - tr_off:
            raise ValueError(f"第 {i} 条翻译记录的字符串长度越界")
        tr = blob[off + tr_off : off + tr_off + tr_len]
        values.append(tr.decode("utf-8", errors="strict"))

    joined = "\n".join(values)
    for required in ("粘贴", "粘贴中...", "极客"):
        if required not in joined:
            raise ValueError(f"当前 translation.bin 缺少预期译文：{required}")
    if "hnayzdf 翻译" in joined:
        raise ValueError("旧译文 hnayzdf 翻译 仍存在")
    if joined.count("极客") != 2:
        raise ValueError(f"预期两条“极客”译文，实际找到 {joined.count('极客')} 条")

    return {
        "version": version,
        "entries": count,
        "entry_size": stride,
        "hash_buckets": buckets,
        "glyph_offset": glyph_off,
        "bytes": len(blob),
    }


def make_embedded_loader(v, path_addr: int, pool_addr: int, apply_addr: int, table_size: int):
    """Use DBI's own file reader to load DBI.nro, then select its trailing table."""
    from dbi_translate.asm import movk_seq
    from dbi_translate.runtime import FILE_MAGIC, STATE_READY_HI

    if not v.font_buf or not apply_addr:
        raise ValueError("本构建器按 DBI 921（含字体覆盖钩子）布局设计")
    if len(SELF_PATH) >= 32:
        raise ValueError("内置 NRO 路径必须小于代码洞中的 32 字节路径槽")

    # DBIPatcher's loader state and v3 table checks are retained. Only the source of
    # (table pointer, table length) changes: they are extracted from the NRO's footer.
    size_check = [
        ("I", "ldr w14, [x10, #0x1c]"),
        ("I", "cbz w14, {ld_exact}"),
        ("I", "add x12, x12, #7"),
        ("I", "bic x12, x12, #7"),
        ("I", "cmp x14, x12"),
        ("I", "b.ne {ld_fail}"),
        ("I", "add x13, x14, #8"),
        ("I", "cmp x11, x13"),
        ("I", "b.lo {ld_fail}"),
        ("I", "b {ld_ok}"),
        ("L", "ld_exact"),
        ("I", "cmp x11, x12"),
        ("I", "b.ne {ld_fail}"),
        ("L", "ld_ok"),
    ]
    published = [("I", f"bl {apply_addr:#x}"), ("I", "b {ld_ret}")]

    return [
        ("I", "stp x29, x30, [sp, #-0x20]!"),
        ("I", "str x19, [sp, #0x10]"),
        ("ADRP", 19, v.state),
        ("I", f"add x19, x19, #{v.state & 0xFFF:#x}"),
        # Initialize the persistent lock state once; tolerate launcher leftovers.
        ("I", "ldr x9, [x19, #8]"),
        ("I", f"movz x10, #{STATE_READY_HI:#x}, lsl #48"),
        ("I", "cmp x9, x10"),
        ("I", "b.eq {sh_done}"),
        ("I", "str xzr, [x19]"),
        ("I", "str x10, [x19, #8]"),
        ("L", "sh_done"),
        ("I", "ldr x9, [x19, #0x10]"),
        ("LDRLIT", 10, pool_addr),
        ("I", "cmp x9, x10"),
        ("I", "b.eq {ld_ret}"),
        ("I", "ldr w9, [x19]"),
        ("I", "cbnz w9, {ld_ret}"),
        ("I", "ldr w9, [x19, #4]"),
        ("I", "cmp w9, #30"),
        ("I", "b.hs {ld_ret}"),
        ("I", "mov w9, #1"),
        ("I", "str w9, [x19]"),
        # Read the running NRO from its standard DBI path into the persistent string.
        ("I", f"mov x0, #{len(SELF_PATH)}"),
        ("ADRP", 1, path_addr),
        ("I", f"add x1, x1, #{path_addr & 0xFFF:#x}"),
        ("ADRP", 8, v.persist),
        ("I", f"add x8, x8, #{v.persist & 0xFFF:#x}"),
        ("I", f"bl {v.reader_fn:#x}"),
        ("ADRP", 9, v.persist),
        ("I", f"add x9, x9, #{v.persist & 0xFFF:#x}"),
        ("I", "ldr x10, [x9]"),             # entire NRO file data
        ("I", "ldr x11, [x9, #8]"),         # entire NRO file length
        ("I", f"cmp x11, #{FOOTER_SIZE}"),
        ("I", "b.lo {ld_fail}"),
        # Footer: 8-byte DBIEMB01 magic, then u64 translation-table length.
        ("I", "add x12, x10, x11"),
        ("I", f"sub x12, x12, #{FOOTER_SIZE}"),
        ("I", "ldr x13, [x12]"),
        *movk_seq(14, FOOTER_MAGIC),
        ("I", "cmp x13, x14"),
        ("I", "b.ne {ld_fail}"),
        ("I", "ldr x14, [x12, #8]"),        # table length
        ("I", f"cmp x14, #32"),
        ("I", "b.lo {ld_fail}"),
        ("I", f"sub x15, x11, #{FOOTER_SIZE}"),
        ("I", "cmp x14, x15"),
        ("I", "b.hi {ld_fail}"),
        ("I", "sub x10, x12, x14"),         # table pointer
        ("I", "mov x11, x14"),              # table length
        # Standard DBITRNS header and version validation.
        ("I", "ldr x12, [x10]"),
        *movk_seq(13, FILE_MAGIC),
        ("I", "cmp x12, x13"),
        ("I", "b.ne {ld_fail}"),
        ("I", "ldr w15, [x10, #8]"),
        ("I", "cmp w15, #2"),
        ("I", "b.eq {ld_ver}"),
        ("I", "cmp w15, #3"),
        ("I", "b.ne {ld_fail}"),
        ("L", "ld_ver"),
        ("I", "ldr w12, [x10, #0xc]"),
        ("I", "ldr w13, [x10, #0x10]"),
        ("I", "umull x12, w12, w13"),
        ("I", "add x12, x12, #0x20"),
        ("I", "cmp w15, #2"),
        ("I", "b.eq {ld_size}"),
        # v3 hash index: u32 bucket count followed by two u32 arrays.
        ("I", "add x13, x12, #4"),
        ("I", "cmp x11, x13"),
        ("I", "b.lo {ld_fail}"),
        ("I", "ldr w13, [x10, x12]"),
        ("I", "cbz w13, {ld_fail}"),
        ("I", "sub w14, w13, #1"),
        ("I", "tst w13, w14"),
        ("I", "b.ne {ld_fail}"),
        ("I", "add x12, x12, #4"),
        ("I", "add x12, x12, x13, lsl #3"),
        ("L", "ld_size"),
        *size_check,
        ("I", "str x10, [x19, #0x18]"),
        ("LDRLIT", 9, pool_addr),
        ("I", "str x9, [x19, #0x10]"),
        ("I", "str wzr, [x19]"),
        *published,
        ("L", "ld_fail"),
        ("I", "ldr w9, [x19, #4]"),
        ("I", "add w9, w9, #1"),
        ("I", "str w9, [x19, #4]"),
        ("I", "str wzr, [x19]"),
        ("L", "ld_ret"),
        ("I", "ldr x19, [sp, #0x10]"),
        ("I", "ldp x29, x30, [sp], #0x20"),
        ("I", "ret"),
    ]


def build(args) -> dict:
    patcher_dir = args.patcher.resolve()
    if not (patcher_dir / "vendor" / "dbi_translate").is_dir():
        raise FileNotFoundError(f"未找到 DBIPatcher 源码目录：{patcher_dir}")

    sys.path.insert(0, str(patcher_dir / "vendor"))
    from dbi_translate.asm import assemble
    from dbi_translate.runtime import (
        PATH_STR,
        STATE_MAGIC,
        apply_glyphs,
        loader as external_loader,
        shared_lookup,
        value_lookup,
    )
    from dbi_translate.versions import VERSIONS

    v = VERSIONS.get("921")
    if v is None:
        raise ValueError("提供的 DBIPatcher 源码没有 DBI 921 配置")

    base = args.base.read_bytes()
    table = args.translation.read_bytes()
    table_info = validate_translation(table)

    if len(base) < 0x80 or base[0x10:0x14] != b"NRO0":
        raise ValueError("基础文件不是有效的 NRO0 文件")
    nro_size = u32(base, 0x18)
    if not (0x80 <= nro_size <= len(base)):
        raise ValueError("NRO header size 字段异常")
    if nro_size < len(base) and base[nro_size : nro_size + 4] != b"ASET":
        raise ValueError("NRO 资产区不是 ASET，拒绝在未知文件结构上追加翻译")

    mod0 = u32(base, 4)
    if mod0 + 16 > len(base) or base[mod0 : mod0 + 4] != b"MOD0":
        raise ValueError("NRO 中找不到有效 MOD0")
    if v.bss_end is None or mod0 + 12 != v.bss_end[0]:
        raise ValueError("DBI 921 的 MOD0 bss_end 偏移与源码配置不符")
    if u32(base, v.bss_end[0]) != v.bss_end[2]:
        raise ValueError(
            "基础 NRO 的 bss_end 与 DBIPatcher 921 源码不匹配，拒绝对未知 NRO 打补丁"
        )

    # Reconstruct the exact 921 code-cave layout emitted by the pinned DBIPatcher source.
    # Keep the original 32-byte path reservation so every subsequent code address matches.
    cave_start, cave_end = v.cave
    path_addr = cave_start
    pool_addr = (cave_start + len(PATH_STR) + 7) & ~7
    addr = pool_addr + 8

    ag, ag_base = b"", 0
    if v.font_buf:
        ag = assemble(apply_glyphs(v, pool_addr), addr)
        ag_base = addr
        addr += len(ag)

    sl = assemble(shared_lookup(v, pool_addr), addr)
    sl_base = addr
    addr += len(sl)

    vl = assemble(value_lookup(v, pool_addr), addr)
    addr += len(vl)

    loader_addr = addr
    old_loader = assemble(external_loader(v, path_addr, pool_addr, ag_base), loader_addr)
    new_loader = assemble(
        make_embedded_loader(v, path_addr, pool_addr, ag_base, len(table)),
        loader_addr,
    )

    if base[path_addr : path_addr + len(PATH_STR)] != PATH_STR:
        raise ValueError("基础 NRO 的 DBIPatcher 路径签名不匹配")
    if base[pool_addr : pool_addr + 8] != struct.pack("<Q", STATE_MAGIC):
        raise ValueError("基础 NRO 的 DBIPatcher 状态常量不匹配")
    if base[loader_addr : loader_addr + len(old_loader)] != old_loader:
        raise ValueError(
            "基础 NRO 的 921 外置翻译加载器与固定版本源码不一致；"
            "为避免破坏 NRO，已停止生成"
        )
    if len(new_loader) > len(old_loader):
        raise ValueError(
            f"内置加载器空间不足：新加载器 {len(new_loader)}B，"
            f"原加载器区域 {len(old_loader)}B"
        )
    if (len(old_loader) - len(new_loader)) % 4:
        raise ValueError("加载器替换长度未对齐")
    if len(base) + len(table) + FOOTER_SIZE >= 0xFFFFFFFF:
        raise ValueError("输出文件长度超出 NRO 32 位大小限制")

    # This strategy deliberately leaves all executable segments, NRO headers,
    # MOD0 offsets, BSS addresses, font buffer and persistent state untouched.
    footer = struct.pack("<QQ", FOOTER_MAGIC, len(table))
    out = bytearray(base)
    out.extend(table)
    out.extend(footer)

    # Change only the path literal and the loader code in the existing patch cave.
    out[path_addr : path_addr + len(PATH_STR)] = SELF_PATH.ljust(len(PATH_STR), b"\0")
    padded_loader = new_loader + (b"\x1f\x20\x03\xd5" * ((len(old_loader) - len(new_loader)) // 4))
    out[loader_addr : loader_addr + len(old_loader)] = padded_loader

    # Validate the appended payload and unchanged NRO executable/BSS metadata.
    payload_start = len(base)
    if out[payload_start : payload_start + len(table)] != table:
        raise ValueError("内置翻译表写入校验失败")
    if out[-FOOTER_SIZE:] != footer:
        raise ValueError("内置翻译表尾部标记写入校验失败")
    if u32(out, 0x18) != nro_size or u32(out, v.bss_end[0]) != v.bss_end[2]:
        raise ValueError("NRO 头或 BSS 地址被意外修改")
    if out[loader_addr : loader_addr + len(new_loader)] != new_loader:
        raise ValueError("内置加载器写入校验失败")

    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(out)

    report = {
        "base_nro": str(args.base),
        "translation": str(args.translation),
        "output": str(args.output),
        "dbi_version": "921",
        "translation_table": table_info,
        "nro_bytes_before": len(base),
        "nro_bytes_after": len(out),
        "embedded_offset": payload_start,
        "embedded_bytes": len(table),
        "footer_magic": "DBIEMB01",
        "loader_offset": loader_addr,
        "loader_old_bytes": len(old_loader),
        "loader_new_bytes": len(new_loader),
        "translation_source_path": SELF_PATH.decode("ascii"),
        "nro_sha256": hashlib.sha256(out).hexdigest(),
        "translation_sha256": hashlib.sha256(table).hexdigest(),
    }
    return report


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=Path, required=True, help="DBIPatcher 921 modified DBI.nro")
    parser.add_argument("--translation", type=Path, required=True, help="translation.bin to embed")
    parser.add_argument("--patcher", type=Path, required=True, help="Pinned DBIPatcher source checkout")
    parser.add_argument("--output", type=Path, required=True, help="Output standalone DBI.nro")
    args = parser.parse_args()

    report = build(args)
    report_path = args.output.with_suffix(args.output.suffix + ".json")
    report_path.write_text(json.dumps(report, ensure_ascii=False, indent=2), encoding="utf-8")
    print(json.dumps(report, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
