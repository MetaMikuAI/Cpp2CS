#!/usr/bin/env python3
"""J0: compare CIL digests between two `recover` output directories.

Pairs methods by (assembly, declaring_type, method_name, signature) extracted from
the emitted assembly metadata referenced by `publication.jsonl`.
"""

from __future__ import annotations

import argparse
import json
import os
import struct
import sys
from pathlib import Path
from typing import Dict, List, Optional, Tuple


# --- Minimal ECMA-335 CLI metadata reader for MethodDef signatures ---

ELEMENT_TYPES = {
    0x01: "void",
    0x02: "bool",
    0x03: "char",
    0x04: "sbyte",
    0x05: "byte",
    0x06: "short",
    0x07: "ushort",
    0x08: "int",
    0x09: "uint",
    0x0A: "long",
    0x0B: "ulong",
    0x0C: "float",
    0x0D: "double",
    0x0E: "string",
    0x16: "typedbyref",
    0x18: "nint",
    0x19: "nuint",
    0x1C: "object",
}

# Coded index tag bit counts and tables (ECMA-335 II.24.2.6)
CODED_INDEXES = {
    "TypeDefOrRef": (2, [0x02, 0x01, 0x1B]),
    "HasConstant": (2, [0x04, 0x08, 0x17]),
    "HasCustomAttribute": (5, [0x06, 0x04, 0x01, 0x02, 0x08, 0x09, 0x0A, 0x00, 0x0E, 0x17, 0x14, 0x11, 0x1A, 0x1B, 0x20, 0x23, 0x26, 0x27, 0x28, 0x2A, 0x2C, 0x2B]),
    "HasFieldMarshal": (1, [0x04, 0x08]),
    "HasDeclSecurity": (2, [0x02, 0x06, 0x20]),
    "MemberRefParent": (3, [0x02, 0x01, 0x1A, 0x06, 0x1B]),
    "HasSemantics": (1, [0x14, 0x17]),
    "MethodDefOrRef": (1, [0x06, 0x0A]),
    "MemberForwarded": (1, [0x04, 0x06]),
    "Implementation": (2, [0x26, 0x23, 0x27]),
    "CustomAttributeType": (3, [0xFF, 0xFF, 0x06, 0x0A, 0xFF]),
    "ResolutionScope": (2, [0x00, 0x1A, 0x23, 0x01]),
    "TypeOrMethodDef": (1, [0x02, 0x06]),
}


def _read_compressed_uint(buf: bytes, pos: int) -> Tuple[int, int]:
    b0 = buf[pos]
    if (b0 & 0x80) == 0:
        return b0, pos + 1
    if (b0 & 0xC0) == 0x80:
        return ((b0 & 0x3F) << 8) | buf[pos + 1], pos + 2
    val = ((b0 & 0x1F) << 24) | (buf[pos + 1] << 16) | (buf[pos + 2] << 8) | buf[pos + 3]
    return val, pos + 4


class CliMetadata:
    """Extracts (declaring_type, method_name, canonical_signature) by MethodDef RID."""

    def __init__(self, path: Path) -> None:
        self.data = path.read_bytes()
        self.sections: List[Tuple[int, int, int, int]] = []
        self._parse_pe_and_cli()

    def _rva_to_offset(self, rva: int) -> int:
        for vaddr, vsize, raw_ptr, raw_size in self.sections:
            span = max(vsize, raw_size)
            if vaddr <= rva < vaddr + span:
                return raw_ptr + (rva - vaddr)
        raise ValueError(f"RVA 0x{rva:x} not in any section")

    def _get_string(self, offset: int) -> str:
        end = self.strings.find(b"\x00", offset)
        if end < 0:
            end = len(self.strings)
        return self.strings[offset:end].decode("utf-8", errors="replace")

    def _get_blob(self, offset: int) -> bytes:
        length, start = _read_compressed_uint(self.blob, offset)
        return self.blob[start : start + length]

    def _parse_pe_and_cli(self) -> None:
        data = self.data
        pe_off = struct.unpack_from("<I", data, 0x3C)[0]
        if data[pe_off : pe_off + 4] != b"PE\x00\x00":
            raise ValueError("Invalid PE signature")
        num_sections = struct.unpack_from("<H", data, pe_off + 6)[0]
        opt_size = struct.unpack_from("<H", data, pe_off + 20)[0]
        opt_off = pe_off + 24
        magic = struct.unpack_from("<H", data, opt_off)[0]
        dd_off = opt_off + (96 if magic == 0x10B else 112)
        cli_rva, cli_size = struct.unpack_from("<II", data, dd_off + 14 * 8)
        if cli_rva == 0:
            raise ValueError("No CLI header")

        sec_off = opt_off + opt_size
        for i in range(num_sections):
            off = sec_off + i * 40
            vsize, vaddr, raw_size, raw_ptr = struct.unpack_from("<IIII", data, off + 8)
            self.sections.append((vaddr, vsize, raw_ptr, raw_size))

        cli_off = self._rva_to_offset(cli_rva)
        meta_rva, meta_size = struct.unpack_from("<II", data, cli_off + 8)
        meta_off = self._rva_to_offset(meta_rva)
        if data[meta_off : meta_off + 4] != b"BSJB":
            raise ValueError("Invalid CLI metadata signature")

        ver_len = struct.unpack_from("<I", data, meta_off + 12)[0]
        pos = meta_off + 16 + ver_len
        pos += 2  # flags
        num_streams = struct.unpack_from("<H", data, pos)[0]
        pos += 2

        streams: Dict[str, bytes] = {}
        for _ in range(num_streams):
            s_off, s_size = struct.unpack_from("<II", data, pos)
            pos += 8
            end = data.find(b"\x00", pos)
            name = data[pos:end].decode("ascii")
            pos = (end + 1 + 3) & ~3
            streams[name] = data[meta_off + s_off : meta_off + s_off + s_size]

        self.strings = streams.get("#Strings", b"")
        self.blob = streams.get("#Blob", b"")
        tilde = streams.get("#~") or streams.get("#-")
        if tilde is None:
            raise ValueError("Missing #~ metadata stream")
        self._parse_tables(tilde)

    def _parse_tables(self, buf: bytes) -> None:
        heap_sizes = buf[6]
        str_idx = 4 if (heap_sizes & 0x01) else 2
        guid_idx = 4 if (heap_sizes & 0x02) else 2
        blob_idx = 4 if (heap_sizes & 0x04) else 2
        valid_mask = struct.unpack_from("<Q", buf, 8)[0]
        pos = 24

        row_counts: Dict[int, int] = {}
        for tid in range(64):
            if (valid_mask >> tid) & 1:
                row_counts[tid] = struct.unpack_from("<I", buf, pos)[0]
                pos += 4

        def tbl_idx(tid: int) -> int:
            return 4 if row_counts.get(tid, 0) >= 65536 else 2

        def coded_idx(name: str) -> int:
            tag_bits, tables = CODED_INDEXES[name]
            limit = 1 << (16 - tag_bits)
            for t in tables:
                if row_counts.get(t, 0) >= limit:
                    return 4
            return 2

        # Row layouts (field sizes in bytes) for tables 0x00..0x2C
        layouts: Dict[int, List[int]] = {
            0x00: [2, str_idx, guid_idx, guid_idx, guid_idx],  # Module
            0x01: [coded_idx("ResolutionScope"), str_idx, str_idx],  # TypeRef
            0x02: [4, str_idx, str_idx, coded_idx("TypeDefOrRef"), tbl_idx(0x04), tbl_idx(0x06)],  # TypeDef
            0x03: [tbl_idx(0x04)],  # FieldPtr
            0x04: [2, str_idx, blob_idx],  # Field
            0x05: [tbl_idx(0x06)],  # MethodPtr
            0x06: [4, 2, 2, str_idx, blob_idx, tbl_idx(0x08)],  # MethodDef
            0x07: [tbl_idx(0x08)],  # ParamPtr
            0x08: [2, 2, str_idx],  # Param
            0x09: [tbl_idx(0x02), coded_idx("TypeDefOrRef")],  # InterfaceImpl
            0x0A: [coded_idx("MemberRefParent"), str_idx, blob_idx],  # MemberRef
            0x0B: [2, coded_idx("HasConstant"), blob_idx],  # Constant
            0x0C: [coded_idx("HasCustomAttribute"), coded_idx("CustomAttributeType"), blob_idx],  # CustomAttribute
            0x0D: [coded_idx("HasFieldMarshal"), blob_idx],  # FieldMarshal
            0x0E: [2, coded_idx("HasDeclSecurity"), blob_idx],  # DeclSecurity
            0x0F: [2, 4, tbl_idx(0x02)],  # ClassLayout
            0x10: [4, tbl_idx(0x04)],  # FieldLayout
            0x11: [blob_idx],  # StandAloneSig
            0x12: [tbl_idx(0x02), tbl_idx(0x14)],  # EventMap
            0x13: [tbl_idx(0x14)],  # EventPtr
            0x14: [2, str_idx, coded_idx("TypeDefOrRef")],  # Event
            0x15: [tbl_idx(0x02), tbl_idx(0x17)],  # PropertyMap
            0x16: [tbl_idx(0x17)],  # PropertyPtr
            0x17: [2, str_idx, blob_idx],  # Property
            0x18: [2, tbl_idx(0x06), coded_idx("HasSemantics")],  # MethodSemantics
            0x19: [tbl_idx(0x02), coded_idx("MethodDefOrRef"), coded_idx("MethodDefOrRef")],  # MethodImpl
            0x1A: [str_idx],  # ModuleRef
            0x1B: [blob_idx],  # TypeSpec
            0x1C: [2, coded_idx("MemberForwarded"), str_idx, tbl_idx(0x1A)],  # ImplMap
            0x1D: [4, tbl_idx(0x04)],  # FieldRVA
            0x1E: [4, 4],  # ENCLog
            0x1F: [4],  # ENCMap
            0x20: [4, 2, 2, 2, 2, 4, blob_idx, str_idx, str_idx],  # Assembly
            0x21: [4],  # AssemblyProcessor
            0x22: [4, 4, 4],  # AssemblyOS
            0x23: [2, 2, 2, 2, 4, blob_idx, str_idx, str_idx, blob_idx],  # AssemblyRef
            0x24: [4, tbl_idx(0x23)],  # AssemblyRefProcessor
            0x25: [4, 4, 4, tbl_idx(0x23)],  # AssemblyRefOS
            0x26: [4, str_idx, blob_idx],  # File
            0x27: [4, 4, str_idx, str_idx, coded_idx("Implementation")],  # ExportedType
            0x28: [4, 4, str_idx, coded_idx("Implementation")],  # ManifestResource
            0x29: [tbl_idx(0x02), tbl_idx(0x02)],  # NestedClass
            0x2A: [2, 2, coded_idx("TypeOrMethodDef"), str_idx],  # GenericParam
            0x2B: [coded_idx("MethodDefOrRef"), blob_idx],  # MethodSpec
            0x2C: [tbl_idx(0x2A), coded_idx("TypeDefOrRef")],  # GenericParamConstraint
        }

        def read_int(offset: int, size: int) -> int:
            return struct.unpack_from("<I" if size == 4 else "<H", buf, offset)[0]

        table_offsets: Dict[int, Tuple[int, int, List[int]]] = {}
        for tid in range(64):
            if tid not in row_counts:
                continue
            fields = layouts[tid]
            row_size = sum(fields)
            table_offsets[tid] = (pos, row_size, fields)
            pos += row_size * row_counts[tid]

        def read_table(tid: int) -> List[List[int]]:
            if tid not in table_offsets:
                return []
            start, row_size, fields = table_offsets[tid]
            rows: List[List[int]] = []
            for r in range(row_counts[tid]):
                p = start + r * row_size
                vals: List[int] = []
                for sz in fields:
                    vals.append(read_int(p, sz))
                    p += sz
                rows.append(vals)
            return rows

        # NestedClass: nested_rid -> enclosing_rid
        nested_map: Dict[int, int] = {}
        for row in read_table(0x29):
            nested_map[row[0]] = row[1]

        # TypeRef names (1-based)
        self.typeref_names: Dict[int, str] = {}
        typeref_rows = read_table(0x01)
        for idx, row in enumerate(typeref_rows, start=1):
            scope, name_off, ns_off = row
            name = self._get_string(name_off)
            ns = self._get_string(ns_off)
            self.typeref_names[idx] = f"{ns}.{name}" if ns else name

        # Resolve nested TypeRef names
        for idx, row in enumerate(typeref_rows, start=1):
            scope = row[0]
            if (scope & 0x3) == 3:  # TypeRef parent
                parent_rid = scope >> 2
                if parent_rid in self.typeref_names:
                    name = self._get_string(row[1])
                    self.typeref_names[idx] = f"{self.typeref_names[parent_rid]}/{name}"

        # TypeDef names & MethodList ranges (1-based)
        typedef_rows = read_table(0x02)
        raw_typedef: Dict[int, Tuple[str, str]] = {}
        for idx, row in enumerate(typedef_rows, start=1):
            raw_typedef[idx] = (self._get_string(row[2]), self._get_string(row[1]))

        self.typedef_names: Dict[int, str] = {}

        def full_typedef_name(rid: int) -> str:
            if rid in self.typedef_names:
                return self.typedef_names[rid]
            ns, name = raw_typedef[rid]
            if rid in nested_map:
                res = f"{full_typedef_name(nested_map[rid])}/{name}"
            else:
                res = f"{ns}.{name}" if ns else name
            self.typedef_names[rid] = res
            return res

        for rid in range(1, len(typedef_rows) + 1):
            full_typedef_name(rid)

        # TypeSpec signatures (1-based)
        self.typespec_blobs: Dict[int, bytes] = {}
        for idx, row in enumerate(read_table(0x1B), start=1):
            self.typespec_blobs[idx] = self._get_blob(row[0])

        # MethodDef rows (1-based) and declaring type mapping
        method_rows = read_table(0x06)
        method_owner: Dict[int, int] = {}
        num_methods = len(method_rows)
        for i, row in enumerate(typedef_rows):
            td_rid = i + 1
            m_start = row[5]
            m_end = typedef_rows[i + 1][5] if i + 1 < len(typedef_rows) else num_methods + 1
            for m_rid in range(m_start, m_end):
                method_owner[m_rid] = td_rid

        self.methods: Dict[int, Tuple[str, str, str]] = {}
        for m_rid, row in enumerate(method_rows, start=1):
            owner_rid = method_owner.get(m_rid, 0)
            decl_type = self.typedef_names.get(owner_rid, "")
            name = self._get_string(row[3])
            sig = self._decode_method_sig(self._get_blob(row[4]))
            self.methods[m_rid] = (decl_type, name, sig)

    def _decode_typedef_or_ref(self, coded: int) -> str:
        tag = coded & 0x3
        rid = coded >> 2
        if tag == 0:
            return self.typedef_names.get(rid, f"TypeDef#{rid}")
        if tag == 1:
            return self.typeref_names.get(rid, f"TypeRef#{rid}")
        if tag == 2:
            blob = self.typespec_blobs.get(rid)
            if blob is not None:
                ty, _ = self._decode_type(blob, 0)
                return ty
            return f"TypeSpec#{rid}"
        return f"Coded#{coded}"

    def _decode_type(self, blob: bytes, pos: int) -> Tuple[str, int]:
        et = blob[pos]
        pos += 1
        if et in ELEMENT_TYPES:
            return ELEMENT_TYPES[et], pos
        if et == 0x0F:  # PTR
            inner, pos = self._decode_type(blob, pos)
            return f"{inner}*", pos
        if et == 0x10:  # BYREF
            inner, pos = self._decode_type(blob, pos)
            return f"{inner}&", pos
        if et in (0x11, 0x12):  # VALUETYPE, CLASS
            coded, pos = _read_compressed_uint(blob, pos)
            return self._decode_typedef_or_ref(coded), pos
        if et == 0x13:  # VAR
            idx, pos = _read_compressed_uint(blob, pos)
            return f"!{idx}", pos
        if et == 0x14:  # ARRAY
            elem, pos = self._decode_type(blob, pos)
            rank, pos = _read_compressed_uint(blob, pos)
            num_sizes, pos = _read_compressed_uint(blob, pos)
            for _ in range(num_sizes):
                _, pos = _read_compressed_uint(blob, pos)
            num_lo, pos = _read_compressed_uint(blob, pos)
            for _ in range(num_lo):
                _, pos = _read_compressed_uint(blob, pos)
            commas = "," * max(0, rank - 1)
            return f"{elem}[{commas}]", pos
        if et == 0x15:  # GENERICINST
            _, pos = _read_compressed_uint(blob, pos)  # class/valuetype byte (1 byte)
            coded, pos = _read_compressed_uint(blob, pos)
            base = self._decode_typedef_or_ref(coded)
            argc, pos = _read_compressed_uint(blob, pos)
            args = []
            for _ in range(argc):
                a, pos = self._decode_type(blob, pos)
                args.append(a)
            return f"{base}<{','.join(args)}>", pos
        if et == 0x1B:  # FNPTR
            sig, pos = self._decode_method_sig_at(blob, pos)
            return f"fnptr({sig})", pos
        if et == 0x1D:  # SZARRAY
            inner, pos = self._decode_type(blob, pos)
            return f"{inner}[]", pos
        if et == 0x1E:  # MVAR
            idx, pos = _read_compressed_uint(blob, pos)
            return f"!!{idx}", pos
        if et in (0x1F, 0x20):  # CMOD_REQD, CMOD_OPT
            coded, pos = _read_compressed_uint(blob, pos)
            mod = self._decode_typedef_or_ref(coded)
            inner, pos = self._decode_type(blob, pos)
            tag = "modreq" if et == 0x1F else "modopt"
            return f"{inner} {tag}({mod})", pos
        if et == 0x45:  # PINNED
            inner, pos = self._decode_type(blob, pos)
            return f"pinned {inner}", pos
        return f"et(0x{et:02x})", pos

    def _decode_method_sig_at(self, blob: bytes, pos: int) -> Tuple[str, int]:
        cc = blob[pos]
        pos += 1
        gen_arity = 0
        if cc & 0x10:  # GENERIC
            gen_arity, pos = _read_compressed_uint(blob, pos)
        param_count, pos = _read_compressed_uint(blob, pos)
        ret, pos = self._decode_type(blob, pos)
        params: List[str] = []
        for _ in range(param_count):
            if pos < len(blob) and blob[pos] == 0x41:  # SENTINEL
                params.append("...")
                pos += 1
            p, pos = self._decode_type(blob, pos)
            params.append(p)
        prefix = "instance " if (cc & 0x20) else ""
        gen = f"<{gen_arity}>" if gen_arity else ""
        return f"{prefix}{ret}{gen}({','.join(params)})", pos

    def _decode_method_sig(self, blob: bytes) -> str:
        sig, _ = self._decode_method_sig_at(blob, 0)
        return sig


MethodKey = Tuple[str, str, str, str]  # (assembly, declaring_type, method_name, signature)


def load_recover_dir(recover_dir: Path) -> Dict[MethodKey, dict]:
    pub_path = recover_dir / "publication.jsonl"
    if not pub_path.is_file():
        raise FileNotFoundError(f"Missing {pub_path}")

    asm_dir = recover_dir / "assemblies"
    meta_cache: Dict[str, Optional[CliMetadata]] = {}

    def get_meta(assembly: str) -> Optional[CliMetadata]:
        if assembly not in meta_cache:
            dll = asm_dir / assembly
            meta_cache[assembly] = CliMetadata(dll) if dll.is_file() else None
        return meta_cache[assembly]

    records: Dict[MethodKey, dict] = {}
    with pub_path.open("r", encoding="utf-8") as f:
        for lineno, raw in enumerate(f, start=1):
            raw = raw.strip()
            if not raw:
                continue
            item = json.loads(raw)
            assembly = item["assembly"]
            decl_type = item.get("declaringType")
            method_name = item.get("methodName")
            signature = item.get("signature")

            if not (decl_type is not None and method_name is not None and signature is not None):
                meta = get_meta(assembly)
                token = item.get("token")
                if meta is not None and isinstance(token, int) and (token >> 24) == 0x06:
                    rid = token & 0x00FFFFFF
                    if rid in meta.methods:
                        decl_type, method_name, signature = meta.methods[rid]

            if decl_type is None or method_name is None or signature is None:
                full = item["method"]
                if "." in full:
                    # Handle ..ctor / ..cctor
                    if full.endswith("..ctor"):
                        decl_type, method_name = full[:-6], ".ctor"
                    elif full.endswith("..cctor"):
                        decl_type, method_name = full[:-7], ".cctor"
                    else:
                        decl_type, method_name = full.rsplit(".", 1)
                else:
                    decl_type, method_name = "", full
                signature = signature or f"token:0x{item.get('definitionToken', 0):x}"

            key: MethodKey = (assembly, decl_type, method_name, signature)
            if key in records:
                raise ValueError(f"Duplicate method key in {pub_path}:{lineno}: {key}")
            records[key] = item

    return records


def format_key(key: MethodKey) -> str:
    assembly, decl_type, method_name, signature = key
    target = f"{decl_type}.{method_name}" if decl_type else method_name
    return f"{assembly}\t{target}\t{signature}"


def is_emitted_clean(rec: Optional[dict]) -> bool:
    return rec is not None and rec.get("hasUnrecovered") is False and bool(rec.get("cil"))


def main() -> int:
    parser = argparse.ArgumentParser(description="J0: compare CIL digests of two recover directories.")
    parser.add_argument("oracle_dir", type=Path, help="Reference (oracle) recover output directory")
    parser.add_argument("new_dir", type=Path, help="New recover output directory")
    args = parser.parse_args()

    oracle = load_recover_dir(args.oracle_dir)
    new = load_recover_dir(args.new_dir)

    same: List[MethodKey] = []
    diff: List[Tuple[MethodKey, str, str]] = []
    oracle_only: List[MethodKey] = []
    oracle_hole: List[MethodKey] = []

    all_keys = sorted(set(oracle.keys()) | set(new.keys()))
    for key in all_keys:
        o_rec = oracle.get(key)
        n_rec = new.get(key)
        o_clean = is_emitted_clean(o_rec)
        n_clean = is_emitted_clean(n_rec)

        if o_clean and n_clean:
            assert o_rec is not None and n_rec is not None
            if o_rec["cil"] == n_rec["cil"]:
                same.append(key)
            else:
                diff.append((key, o_rec["cil"], n_rec["cil"]))
        elif o_clean and not n_clean:
            oracle_only.append(key)
        elif not o_clean and n_clean:
            oracle_hole.append(key)

    print(f"相同: {len(same)}")
    print(f"不同: {len(diff)}")
    print(f"参照有而新树没有: {len(oracle_only)}")
    print(f"参照有洞: {len(oracle_hole)}")
    print()

    for key in same:
        print(f"相同\t{format_key(key)}")
    for key, o_cil, n_cil in diff:
        print(f"不同\t{format_key(key)}\t{o_cil}\t{n_cil}")
    for key in oracle_only:
        print(f"参照有而新树没有\t{format_key(key)}")
    for key in oracle_hole:
        print(f"参照有洞\t{format_key(key)}")

    return 0


if __name__ == "__main__":
    sys.exit(main())
