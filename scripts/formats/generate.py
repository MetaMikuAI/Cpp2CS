#!/usr/bin/env python3
"""从各 Unity 版本的 libil2cpp 头文件生成格式表。

用法：generate.py <头文件目录> [--jobs N]，目录里每个版本一个 <版本>.h。只需要 g++。
输出 src/Cpp2CS.Runtime/Formats/il2cpp-formats.tsv：每一列是一种格式，相同的版本并成一列；每一行是一项事实。
增加一个版本：把头文件放进目录，扩大下面的 RANGE，重新运行。
"""
import argparse
import collections
import concurrent.futures
import hashlib
import pathlib
import re
import subprocess
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
OUTPUT = HERE.parent.parent / "src/Cpp2CS.Runtime/Formats/il2cpp-formats.tsv"
# 收录的正式版范围（含两端的次版本）。
RANGE = ((2020, 2), (6000, 4))
ABSENT = "-"
# 元数据文件头的版本号，头文件里没有；从哪个正式版开始变，出自各版本 libil2cpp 的 GlobalMetadata.cpp。
METADATA = [((2020, 2, 0), 27), ((2021, 2, 0), 29), ((2021, 3, 40), 31), ((2022, 1, 0), 29), ((2022, 3, 33), 31), ((2023, 1, 0), 29), ((6000, 0, 10), 31), ((6000, 3, 0), 39)]

# 元数据文件里逐项读取的结构。字段按头文件里的次序。
TABLES = {
    "Type": "Il2CppTypeDefinition", "Method": "Il2CppMethodDefinition", "Parameter": "Il2CppParameterDefinition", "Field": "Il2CppFieldDefinition",
    "Property": "Il2CppPropertyDefinition", "Event": "Il2CppEventDefinition", "Image": "Il2CppImageDefinition", "Assembly": "Il2CppAssemblyDefinition",
    "AssemblyName": "Il2CppAssemblyNameDefinition", "GenericContainer": "Il2CppGenericContainer", "GenericParameter": "Il2CppGenericParameter",
    "FieldDefault": "Il2CppFieldDefaultValue", "ParameterDefault": "Il2CppParameterDefaultValue", "FieldRef": "Il2CppFieldRef",
    "InterfaceOffset": "Il2CppInterfaceOffsetPair", "StringLiteral": "Il2CppStringLiteral", "AttributeRange": "Il2CppCustomAttributeDataRange",
    "AttributeTypeRange": "Il2CppCustomAttributeTypeRange",
}
# 只有一列的表：每项一个索引。
ARRAYS = {
    "Interface": "TypeIndex", "GenericConstraint": "TypeIndex", "NestedType": "int32_t", "VTable": "uint32_t", "AssemblyReference": "int32_t", "AttributeType": "int32_t",
}
WIDTHS = {"int8_t": 1, "uint8_t": 1, "int16_t": 2, "uint16_t": 2, "int32_t": 4, "uint32_t": 4}
# 按所指的表有多少项写成 1、2 或 4 字节的索引，和从哪个元数据版本开始。头文件给的是读入内存之后的形式，看不出来；
# 出自 libil2cpp 的 MetadataDeserialization.h 与 GlobalMetadata.cpp。读取时按“表的字节数 = 项数 × 每项大小”逐表核对。
VARIABLE = {"TypeIndex": 38, "TypeDefinitionIndex": 38, "GenericContainerIndex": 38, "ParameterIndex": 39}
# 文件头各段在不同版本里的名字。
SECTIONS = {
    "stringLiteral": "stringLiterals", "string": "strings", "attributeDataRange": "attributeDataRanges", "attributesInfo": "attributeTypeRanges",
    "unresolvedVirtualCallParameterTypes": "unresolvedIndirectCallParameterTypes", "unresolvedVirtualCallParameterRanges": "unresolvedIndirectCallParameterRanges",
}


def parse(version):
    m = re.fullmatch(r"(\d+)\.(\d+)\.(\d+)f(\d+)", version)
    return tuple(map(int, m.groups())) if m else None


def structure(text, name):
    m = re.search(r"typedef struct %s\s*\{(.*?)\n\}\s*%s;" % (name, name), text, re.S)
    if not m:
        return None
    body = re.sub(r"/\*.*?\*/|//[^\n]*", "", m.group(1), flags=re.S)
    return [(t, n, a) for t, n, a in re.findall(r"^\s*(?:const\s+)?([A-Za-z_]\w*)\s+(\w+)(\[[^\]]*\])?\s*;", body, re.M)]


def constant(text, name):
    m = re.search(r"(?:#define\s+%s\s+|%s\s*=\s*)(\w+)" % (name, name), text)
    return int(m.group(1), 0) if m else None


def metadata(text, header_version):
    rows = {}
    typedefs = {n: t for t, n in re.findall(r"typedef\s+(u?int\d+_t)\s+(\w+);", text)}

    def scalar(kind):
        if kind in VARIABLE and header_version >= VARIABLE[kind]:
            return kind
        raw = typedefs.get(kind, kind)
        return ("u" if raw.startswith("u") else "i") + str(8 * WIDTHS[raw])

    for table, name in TABLES.items():
        fields = structure(text, name)
        for kind, field, array in fields or []:
            if kind == "Il2CppAssemblyNameDefinition":
                cell = "AssemblyName"
            elif array:
                size = array.strip("[]")
                cell = f"bytes{constant(text, size) if not size.isdigit() else int(size)}"
            else:
                cell = scalar(kind)
            rows[f"{table}.{field}"] = cell
    rows.update({f"{table}.index": scalar(kind) for table, kind in ARRAYS.items()})
    sections, triples = [], False
    for kind, field, _ in structure(text, "Il2CppGlobalMetadataHeader"):
        if kind == "Il2CppSectionMetadata":
            triples = True
            sections.append(field)
        elif field.endswith("Offset"):
            sections.append(field.removesuffix("Offset"))
    rows["Header.style"] = "sized" if triples else "plain"
    for index, name in enumerate(sections):
        rows[f"Header.{SECTIONS.get(name, name)}"] = str(index)
    return rows


def probe(header, abi, text):
    with tempfile.TemporaryDirectory() as directory:
        binary = pathlib.Path(directory, "probe")
        flags = ["-mms-bitfields"] if abi == "msvc" else []
        if "Il2CppTokenAdjustorThunkPair;" in text:
            flags.append("-DHAS_ADJUSTOR_PAIR")
        compiled = subprocess.run(["g++", "-std=c++20", "-w", "-O0", "-fpermissive", *flags, f'-DHEADER="{header}"', str(HERE / "probe.cpp"), "-o", str(binary)],
                                  stderr=subprocess.PIPE, text=True)
        if compiled.returncode:
            raise SystemExit(f"{header.stem} 编译失败：\n{compiled.stderr[:2000]}")
        return dict(line.split() for line in subprocess.run([str(binary)], check=True, capture_output=True, text=True).stdout.splitlines())


def describe(job):
    header, header_version = job
    text = header.read_text(encoding="utf-8", errors="replace")
    itanium, msvc = probe(header, "itanium", text), probe(header, "msvc", text)
    rows = dict(itanium)
    # MSVC 的布局只写与 Itanium 不同的项。
    rows.update({f"msvc.{k}": msvc.get(k, ABSENT) for k in itanium.keys() | msvc.keys() if msvc.get(k) != itanium.get(k)})
    rows.update(metadata(text, header_version))
    rows["Header.version"] = str(header_version)
    return rows


def merge_order(sequences):
    """各列里行的次序合成一个：新出现的行放在它前面那一行之后。"""
    order = []
    for sequence in sequences:
        previous = -1
        for name in sequence:
            if name in order:
                previous = order.index(name)
            else:
                order.insert(previous + 1, name)
                previous += 1
    return order


def ranges(versions, everything):
    """连续的版本写成 a..b；连续是指中间没有别的列的版本。"""
    result, chosen = [], set(versions)
    run = []
    for version in everything + [None]:
        if version in chosen:
            run.append(version)
        elif run:
            result.append(run[0] if len(run) == 1 else f"{run[0]}..{run[-1]}")
            run = []
    return ",".join(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("headers", type=pathlib.Path)
    parser.add_argument("--jobs", type=int, default=4)
    arguments = parser.parse_args()
    versions = sorted((p.stem for p in arguments.headers.glob("*.h") if parse(p.stem) and RANGE[0] <= parse(p.stem)[:2] <= RANGE[1]), key=parse)
    known = {v: max(m for m in METADATA if m[0] <= parse(v)[:3])[1] for v in versions}
    unique = {}
    for version in versions:
        path = arguments.headers / f"{version}.h"
        unique.setdefault((hashlib.md5(path.read_bytes()).hexdigest(), known[version]), []).append(version)
    jobs = [((arguments.headers / f"{group[0]}.h").resolve(), key[1]) for key, group in unique.items()]
    with concurrent.futures.ProcessPoolExecutor(arguments.jobs) as pool:
        described = list(pool.map(describe, jobs))
    columns = collections.OrderedDict()
    for rows, group in zip(described, unique.values()):
        columns.setdefault(tuple(sorted(rows.items())), (rows, []))[1].extend(group)
    columns = sorted(columns.values(), key=lambda c: min(map(parse, c[1])))
    order = merge_order([list(rows) for rows, _ in columns])
    names = [min(group, key=parse) for _, group in columns]
    lines = ["# 由 scripts/formats/generate.py 从 libil2cpp 头文件生成，不要手改。列：一种格式，以其中最早的正式版命名；“-”表示没有这一项。",
             "\t".join(["name", *names]), "\t".join(["versions", *(ranges(group, versions) for _, group in columns)])]
    for name in order:
        cells = [rows.get(name, rows.get(name.removeprefix("msvc."), ABSENT)) for rows, _ in columns]
        lines.append("\t".join([name, *cells]))
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    OUTPUT.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"{len(versions)} 个正式版，{len(jobs)} 种头文件，{len(columns)} 种格式，{len(order)} 项")


if __name__ == "__main__":
    main()
