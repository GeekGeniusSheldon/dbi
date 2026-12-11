#!/usr/bin/env python3
"""Build a self-contained DBI 921 NRO with translation.bin appended to the file.

The original NRO executable/data/BSS layout stays unchanged. A 16-byte footer is
appended after the existing ASET payload. The injected loader reads DBI.nro itself,
uses a tiny helper in the unused tail of the existing code cave to locate the table,
then runs the original DBIPatcher DBITRNS validation and publishes its pointer.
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
            raise ValueError(f"无字形区的翻译表长度不匹配：预期 {index_end}，实际 {len(blob)}")
    elif glyph_off < index_end or glyph_off % 8 or glyph_off + 8 > len(blob):
        raise ValueError("字形区偏移无效")

    values = []
    for i in range(count):
        off = 32 + i * stride
        ru_len, tr_len = struct.unpack_from("<HH", blob, off)
        if ru_len > tr_off - ru_off or tr_len > stride - tr_off:
            raise ValueError(f"第 {i} 条翻译记录的字符串长度越界")
        values.append(blob[off + tr_off : off + tr_off + tr_len].decode("utf-8", errors="strict"))

    joined = "\n".join(values)
    for required in (
        "粘贴",
        "粘贴中...",
        "极客",
        "{}: {:.0} FW:{}{} SDK:{} 极客",
        "{}: {:.0} FW:{{}}{{}} SDK:{{}} 极客",
    ):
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



STATUS_TRANSLATIONS = {
    "{}-{} FW:{}{} SDK:{}": "{}: {:.0} FW:{}{} SDK:{} 极客",
    "{}-{} FW:{{}}{{}} SDK:{{}}": "{}: {:.0} FW:{{}}{{}} SDK:{{}} 极客",
}

STATUS_FORMAT_KEYS = tuple(STATUS_TRANSLATIONS)


def patch_translation_table(blob: bytes) -> tuple[bytes, dict]:
    """Fix only the two top-left DBI status-bar translation templates."""
    data = bytearray(blob)
    if len(data) < 32 or data[:8] != b"DBITRNS\0":
        raise ValueError("无法修正翻译表：DBITRNS 文件头无效")

    version, count, stride, ru_off, tr_off, _glyph_off = struct.unpack_from("<6I", data, 8)
    if version != 3 or stride <= tr_off or ru_off < 4:
        raise ValueError("无法修正翻译表：只支持有效的 DBITRNS v3")
    if 32 + count * stride + 4 > len(data):
        raise ValueError("无法修正翻译表：条目区被截断")

    capacity = stride - tr_off
    found = set()
    updated_rows = 0

    for i in range(count):
        off = 32 + i * stride
        ru_len, tr_len = struct.unpack_from("<HH", data, off)
        if ru_len > tr_off - ru_off or tr_len > capacity:
            raise ValueError(f"无法修正翻译表：第 {i} 条记录长度越界")
        source = bytes(data[off + ru_off : off + ru_off + ru_len]).decode("utf-8", errors="strict")
        if source not in STATUS_TRANSLATIONS:
            continue

        target = STATUS_TRANSLATIONS[source]
        encoded = target.encode("utf-8")
        if len(encoded) > capacity:
            raise ValueError("状态栏译文超过固定记录空间")
        found.add(source)
        start = off + tr_off
        current = bytes(data[start : start + tr_len]).decode("utf-8", errors="strict")
        if current != target:
            data[start : start + capacity] = b"\0" * capacity
            data[start : start + len(encoded)] = encoded
            struct.pack_into("<H", data, off + 2, len(encoded))
            updated_rows += 1

    missing = [key for key in STATUS_TRANSLATIONS if key not in found]
    if missing:
        raise ValueError("缺少顶部状态栏翻译模板：" + "; ".join(missing))

    # Rebuild both v3 hash indexes because translated values changed.
    entries_end = 32 + count * stride
    buckets = struct.unpack_from("<I", data, entries_end)[0]
    if buckets == 0 or buckets & (buckets - 1):
        raise ValueError("v3 哈希桶数无效")
    index = bytearray(4 + 8 * buckets)
    struct.pack_into("<I", index, 0, buckets)
    key_buckets = [0] * buckets
    value_buckets = [0] * buckets

    def fnv1a(value: bytes) -> int:
        h = 0x811C9DC5
        for byte in value:
            h = ((h ^ byte) * 0x01000193) & 0xFFFFFFFF
        return h

    seen_keys = set()
    seen_values = set()
    for i in range(count):
        off = 32 + i * stride
        ru_len, tr_len = struct.unpack_from("<HH", data, off)
        key = bytes(data[off + ru_off : off + ru_off + ru_len])
        value = bytes(data[off + tr_off : off + tr_off + tr_len])
        if key not in seen_keys:
            seen_keys.add(key)
            slot = fnv1a(key) & (buckets - 1)
            while key_buckets[slot]:
                slot = (slot + 1) & (buckets - 1)
            key_buckets[slot] = i + 1
        if value and value not in seen_values:
            seen_values.add(value)
            slot = fnv1a(value) & (buckets - 1)
            while value_buckets[slot]:
                slot = (slot + 1) & (buckets - 1)
            value_buckets[slot] = i + 1

    struct.pack_into(f"<{buckets}I", index, 4, *key_buckets)
    struct.pack_into(f"<{buckets}I", index, 4 + 4 * buckets, *value_buckets)
    data[entries_end:] = index

    return bytes(data), {
        "status_templates_updated": updated_rows,
        "status_templates_verified": len(found),
        "hash_buckets_rebuilt": buckets,
    }

def make_footer_helper(helper_addr: int):
    """X10=file data, X11=file size -> X10=table, X11=table size, X12=DBITRNS magic.

    On an invalid footer, X12 is zero, so the original loader's FILE_MAGIC compare
    follows its normal failure path. The caller already checked file size >= 32.
    """
    from dbi_translate.asm import movk_seq

    return [
        ("I", "add x12, x10, x11"),
        ("I", f"sub x12, x12, #{FOOTER_SIZE}"),
        ("I", "ldr x14, [x12]"),
        *movk_seq(15, FOOTER_MAGIC),
        ("I", "cmp x14, x15"),
        ("I", "b.ne {bad}"),
        ("I", "ldr x14, [x12, #8]"),
        ("I", "cmp x14, #32"),
        ("I", "b.lo {bad}"),
        ("I", f"sub x13, x11, #{FOOTER_SIZE}"),
        ("I", "cmp x14, x13"),
        ("I", "b.hi {bad}"),
        ("I", "sub x10, x12, x14"),
        ("I", "mov x11, x14"),
        ("I", "ldr x12, [x10]"),
        ("I", "ret"),
        ("L", "bad"),
        ("I", "mov x12, xzr"),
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
    if len(SELF_PATH) >= len(PATH_STR):
        raise ValueError("内置 DBI 路径超出原路径槽")

    base = args.base.read_bytes()
    table, translation_fixes = patch_translation_table(args.translation.read_bytes())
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
        raise ValueError("基础 NRO 的 bss_end 与 DBIPatcher 921 源码不匹配")

    # Recreate the exact Patcher code-cave order and the external loader bytes.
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
    addr += len(sl)
    vl = assemble(value_lookup(v, pool_addr), addr)
    addr += len(vl)

    loader_addr = addr
    old_loader = assemble(external_loader(v, path_addr, pool_addr, ag_base), loader_addr)
    loader_end = loader_addr + len(old_loader)

    if base[path_addr : path_addr + len(PATH_STR)] != PATH_STR:
        raise ValueError("基础 NRO 的 DBIPatcher 路径签名不匹配")
    if base[pool_addr : pool_addr + 8] != struct.pack("<Q", STATE_MAGIC):
        raise ValueError("基础 NRO 的 DBIPatcher 状态常量不匹配")
    if base[loader_addr:loader_end] != old_loader:
        raise ValueError("基础 NRO 的 921 外置翻译加载器与固定版本源码不一致")

    # Patcher clears the whole 5208-byte dead-function cave before writing code.
    # Use its unused zero-filled tail for a helper, without moving any existing code.
    tail_start = cave_end
    while tail_start > loader_end and base[tail_start - 1] == 0:
        tail_start -= 1
    helper_addr = (tail_start + 3) & ~3
    helper_program = make_footer_helper(helper_addr)
    helper = assemble(helper_program, helper_addr)
    if helper_addr + len(helper) > cave_end:
        raise ValueError(
            f"代码洞尾部空间不足：需要 {len(helper)}B，"
            f"可用 {cave_end - helper_addr}B"
        )
    if any(base[helper_addr : helper_addr + len(helper)]):
        raise ValueError("代码洞辅助函数区域不是全零，停止修改")

    # Keep the original loader length: replace its x0 path length and one table-data
    # load with BL to the helper. This keeps every following Patcher routine address fixed.
    program = list(external_loader(v, path_addr, pool_addr, ag_base))
    path_idx = program.index(("I", "mov x0, #32"))
    magic_idx = program.index(("I", "ldr x12, [x10]"))
    program[path_idx] = ("I", f"mov x0, #{len(SELF_PATH)}")
    program[magic_idx] = ("I", f"bl {helper_addr:#x}")
    new_loader = assemble(program, loader_addr)
    if len(new_loader) != len(old_loader):
        raise ValueError("内置加载器长度变化，可能覆盖后续代码，停止修改")

    footer = struct.pack("<QQ", FOOTER_MAGIC, len(table))
    out = bytearray(base)
    out.extend(table)
    out.extend(footer)
    out[path_addr : path_addr + len(PATH_STR)] = SELF_PATH.ljust(len(PATH_STR), b"\0")
    out[loader_addr:loader_end] = new_loader
    out[helper_addr : helper_addr + len(helper)] = helper

    # The executable segments, NRO header, BSS and all existing code addresses stay fixed.
    if u32(out, 0x18) != nro_size or u32(out, v.bss_end[0]) != v.bss_end[2]:
        raise ValueError("NRO 头或 BSS 地址被意外修改")
    if out[path_addr : path_addr + len(PATH_STR)] != SELF_PATH.ljust(len(PATH_STR), b"\0"):
        raise ValueError("NRO 自身路径写入校验失败")
    if out[loader_addr:loader_end] != new_loader or out[helper_addr:helper_addr + len(helper)] != helper:
        raise ValueError("加载器或辅助函数写入校验失败")
    if out[len(base):len(base) + len(table)] != table or out[-FOOTER_SIZE:] != footer:
        raise ValueError("内置翻译表或尾部标记写入校验失败")

    args.output.parent.mkdir(parents=True, exist_ok=True)
    patched_translation_path = args.output.parent / "translation.bin"
    patched_translation_path.write_bytes(table)
    args.output.write_bytes(out)

    report = {
        "base_nro": str(args.base),
        "translation_source": str(args.translation),
        "translation": str(patched_translation_path),
        "translation_fixes": translation_fixes,
        "output": str(args.output),
        "dbi_version": "921",
        "translation_table": table_info,
        "nro_bytes_before": len(base),
        "nro_bytes_after": len(out),
        "embedded_offset": len(base),
        "embedded_bytes": len(table),
        "footer_magic": "DBIEMB01",
        "self_path": SELF_PATH.decode("ascii"),
        "loader_offset": loader_addr,
        "loader_bytes": len(new_loader),
        "helper_offset": helper_addr,
        "helper_bytes": len(helper),
        "unused_cave_bytes_after_helper": cave_end - (helper_addr + len(helper)),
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
