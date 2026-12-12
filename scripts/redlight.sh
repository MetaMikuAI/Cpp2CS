#!/usr/bin/env bash
# 检查《Cpp2CS-19-设计图纸.md》第 10 节的第 1–6 条红灯。
# 无违规时无输出且退出码为 0；有违规时逐条输出 文件:行号: [R#] 说明，退出码非零。
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

python3 - "$ROOT" <<'PY'
import os
import re
import sys
from pathlib import Path
from typing import Dict, List, Set, Tuple

root = Path(sys.argv[1])
violations: List[str] = []


def add_violation(rel_path: Path, line: int, rule: int, message: str) -> None:
    violations.append(f"{rel_path.as_posix()}:{line}: [R{rule}] {message}")


# --- Rule 1: csproj project reference whitelist (图纸 3.1) ---
ALL_SRC_LIBS: Set[str] = {
    "Cpp2CS.Image",
    "Cpp2CS.Model",
    "Cpp2CS.Runtime",
    "Cpp2CS.Ir",
    "Cpp2CS.Managed",
    "Cpp2CS.Input",
    "Cpp2CS.Waist",
    "Cpp2CS.Machine",
    "Cpp2CS.Facts",
    "Cpp2CS.Front.Arm64",
    "Cpp2CS.Front.X64",
    "Cpp2CS.Kernel.Vocabulary",
    "Cpp2CS.Catalog",
    "Cpp2CS.Kernel",
    "Cpp2CS.Output",
}

WHITELIST: Dict[str, Set[str]] = {
    "Cpp2CS.Image": set(),
    "Cpp2CS.Model": {"Cpp2CS.Image"},
    "Cpp2CS.Runtime": {"Cpp2CS.Model"},
    "Cpp2CS.Ir": {"Cpp2CS.Model", "Cpp2CS.Runtime"},
    "Cpp2CS.Managed": {"Cpp2CS.Model", "Cpp2CS.Runtime", "Cpp2CS.Ir"},
    "Cpp2CS.Input": {"Cpp2CS.Image", "Cpp2CS.Model"},
    "Cpp2CS.Waist": {"Cpp2CS.Image", "Cpp2CS.Model", "Cpp2CS.Runtime", "Cpp2CS.Ir"},
    "Cpp2CS.Machine": {"Cpp2CS.Image", "Cpp2CS.Model", "Cpp2CS.Runtime", "Cpp2CS.Ir", "Cpp2CS.Waist"},
    "Cpp2CS.Facts": {"Cpp2CS.Image", "Cpp2CS.Model", "Cpp2CS.Runtime", "Cpp2CS.Ir", "Cpp2CS.Waist", "Cpp2CS.Machine"},
    "Cpp2CS.Front.Arm64": {"Cpp2CS.Image", "Cpp2CS.Model", "Cpp2CS.Runtime", "Cpp2CS.Ir", "Cpp2CS.Waist", "Cpp2CS.Machine", "Cpp2CS.Facts"},
    "Cpp2CS.Front.X64": {"Cpp2CS.Image", "Cpp2CS.Model", "Cpp2CS.Runtime", "Cpp2CS.Ir", "Cpp2CS.Waist", "Cpp2CS.Machine", "Cpp2CS.Facts"},
    "Cpp2CS.Kernel.Vocabulary": {"Cpp2CS.Model", "Cpp2CS.Runtime"},
    "Cpp2CS.Catalog": {"Cpp2CS.Model", "Cpp2CS.Runtime", "Cpp2CS.Kernel.Vocabulary"},
    "Cpp2CS.Kernel": {
        "Cpp2CS.Model",
        "Cpp2CS.Runtime",
        "Cpp2CS.Ir",
        "Cpp2CS.Managed",
        "Cpp2CS.Waist",
        "Cpp2CS.Machine",
        "Cpp2CS.Facts",
        "Cpp2CS.Kernel.Vocabulary",
        "Cpp2CS.Catalog",
    },
    "Cpp2CS.Output": {"Cpp2CS.Model", "Cpp2CS.Runtime", "Cpp2CS.Ir", "Cpp2CS.Managed", "Cpp2CS.Facts"},
    "Cpp2CS.Pipeline": set(ALL_SRC_LIBS),
    "Cpp2CS.Cli": set(ALL_SRC_LIBS) | {"Cpp2CS.Pipeline"},
    "Cpp2CS.Judge": set(ALL_SRC_LIBS) | {"Cpp2CS.Pipeline", "Cpp2CS.Cli"},
}

props_file = root / "Directory.Build.props"
if props_file.is_file():
    props_text = props_file.read_text(encoding="utf-8")
    if not re.search(r"<DisableTransitiveProjectReferences>\s*true\s*</DisableTransitiveProjectReferences>", props_text, re.IGNORECASE):
        add_violation(props_file.relative_to(root), 1, 1, "Directory.Build.props 未设置 DisableTransitiveProjectReferences=true")
else:
    add_violation(Path("Directory.Build.props"), 1, 1, "缺少 Directory.Build.props")

proj_ref_re = re.compile(r'<ProjectReference\b[^>]*\bInclude\s*=\s*"([^"]+)"')
for base in ("src", "tests"):
    base_dir = root / base
    if not base_dir.is_dir():
        continue
    for csproj in sorted(base_dir.rglob("*.csproj")):
        if any(part in ("bin", "obj") for part in csproj.parts):
            continue
        proj_name = csproj.stem
        rel = csproj.relative_to(root)
        if proj_name not in WHITELIST:
            add_violation(rel, 1, 1, f"白名单之外的工程: {proj_name}")
            continue
        allowed = WHITELIST[proj_name]
        for lineno, line in enumerate(csproj.read_text(encoding="utf-8").splitlines(), start=1):
            for m in proj_ref_re.finditer(line):
                target = Path(m.group(1).replace("\\", "/")).stem
                if target not in allowed:
                    add_violation(rel, lineno, 1, f"{proj_name} 不允许引用 {target}")


# --- Helpers for scanning C# source files ---
ARCH_FREE_PROJECTS = [
    "Cpp2CS.Ir",
    "Cpp2CS.Waist",
    "Cpp2CS.Machine",
    "Cpp2CS.Facts",
    "Cpp2CS.Kernel.Vocabulary",
    "Cpp2CS.Catalog",
    "Cpp2CS.Kernel",
    "Cpp2CS.Managed",
    "Cpp2CS.Output",
]


def iter_cs_files(project_names: List[str]) -> List[Tuple[str, Path]]:
    results: List[Tuple[str, Path]] = []
    for proj in project_names:
        pdir = root / "src" / proj
        if not pdir.is_dir():
            continue
        for f in sorted(pdir.rglob("*.cs")):
            if any(part in ("bin", "obj") for part in f.parts):
                continue
            results.append((proj, f))
    return results


def strip_comments_preserve_lines(text: str) -> List[str]:
    """Strip // and /* */ comments while keeping string literals intact and preserving line count."""
    out: List[str] = []
    i = 0
    n = len(text)
    in_str = False
    in_verbatim = False
    in_char = False
    in_block_comment = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_block_comment:
            if ch == "*" and nxt == "/":
                in_block_comment = False
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if in_verbatim:
                if ch == '"' and nxt == '"':
                    out.append(nxt)
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
                    in_verbatim = False
            else:
                if ch == "\\" and i + 1 < n:
                    out.append(nxt)
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
            i += 1
            continue
        if in_char:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == "'":
                in_char = False
            i += 1
            continue

        if ch == "/" and nxt == "/":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "*":
            in_block_comment = True
            out.append("  ")
            i += 2
            continue
        if ch == "@" and nxt == '"':
            in_str = True
            in_verbatim = True
            out.append('@"')
            i += 2
            continue
        if ch == '"':
            in_str = True
            in_verbatim = False
            out.append(ch)
            i += 1
            continue
        if ch == "'":
            in_char = True
            out.append(ch)
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out).splitlines()


def split_ident_tokens(name: str) -> List[str]:
    """Split CamelCase / snake_case / dot-separated names into lowercase tokens."""
    parts = re.split(r"[^A-Za-z0-9]+", name)
    tokens: List[str] = []
    for p in parts:
        if not p:
            continue
        for tok in re.findall(r"[A-Z]+(?=[A-Z][a-z]|\d|$)|[A-Z]?[a-z]+|\d+", p):
            tokens.append(tok.lower())
    return tokens


# --- Rule 2: no architecture checks, platform names, or forbidden filenames ---
FORBIDDEN_FILENAME_TOKENS = {
    "arm", "arm64", "aarch64", "a64", "aapcs", "aapcs64",
    "x64", "x86", "amd64", "sysv",
    "win", "win32", "win64", "windows",
    "msvc", "clang", "elf", "pe", "pe32", "pe64", "itanium", "fh4",
}

FORBIDDEN_CODE_PATTERNS = [
    (re.compile(r"\bFront\.(Arm64|X64)\b"), "引用前端命名空间"),
    (re.compile(r"\b(InstructionSet|TargetAbi|Architecture)\s*(\.|==|!=)"), "架构或目标 ABI 判断"),
    (re.compile(r"\b(Arm64|AArch64|Aapcs64|X86_64|X64|Win64|Win32|Windows|Msvc|Clang|SysV|Itanium)[A-Za-z0-9_]*\b"), "平台/架构/工具链专有标识"),
    (re.compile(r"\b(Elf|Pe)(Image|Document|Tables|Section|Header|Reloc|Reader|Loader)[A-Za-z0-9_]*\b"), "二进制格式专有标识"),
    (re.compile(r"\.Is(Arm64|X64|X86|Windows|Win64|Elf|Pe|Msvc|Clang|SysV|Itanium)\b"), "平台/架构判断属性"),
]

# --- Rule 3: no hardcoded register numbers ---
FORBIDDEN_REG_PATTERNS = [
    (re.compile(r"\bStorage\.(Gpr|Vec|Fp|Reg|Register|X|W|R|V)\s*\(\s*\d+\b"), "写死的物理寄存器编号"),
    (re.compile(r"\bBank\.(Gpr|Vec|Fp)\s*,\s*\d+\b"), "写死的寄存器 bank 与编号"),
    (re.compile(r"\b(Reg|Register)\.(X|W|V|D|S|Q|R)\d+\b"), "写死的架构寄存器常量"),
    (re.compile(r"\b(Reg|Register)\.(Rax|Rbx|Rcx|Rdx|Rsi|Rdi|Rbp|Rsp|Rip|Eax|Ebx|Ecx|Edx|Sp|Lr|Fp|Xzr|Wzr|Xmm\d+)\b"), "写死的架构寄存器名"),
    (re.compile(r'"(x(?:[0-9]|[12][0-9]|30)|w(?:[0-9]|[12][0-9]|30)|xzr|wzr|sp|lr|rax|rbx|rcx|rdx|rsi|rdi|rbp|rsp|rip|r(?:[89]|1[0-5])|xmm(?:[0-9]|1[0-5]))"'), "写死的寄存器名字符串"),
]

# --- Rule 4: no matching by instruction count ---
FORBIDDEN_INSN_COUNT_PATTERNS = [
    (re.compile(r"\b(Instructions|Insns)\s*\.\s*(Count|Length)\s*(==|!=)\s*[2-9]\d*\b"), "按指令条数常量匹配"),
    (re.compile(r"\b(Instructions|Insns)\s*\.\s*(Count|Length)\s*(<=|<)\s*([2-9]|1[0-6])\b"), "按短指令条数窗口匹配"),
    (re.compile(r"\b(InstructionCount|InsnCount|MaxInstructions|MaxInstructionWindow)\b"), "按指令条数窗口匹配"),
    (re.compile(r"\bStatements\s*\.\s*(Count|Length)\s*(==|!=)\s*[2-9]\d*\b"), "按语句条数常量匹配"),
    (re.compile(r"\bStatements\s*\.\s*(Count|Length)\s*(<=|<)\s*([2-9]|1[0-6])\b"), "按短语句条数窗口匹配"),
]

# --- Rule 5: no branching by method/type/assembly name or hardcoded address ---
FORBIDDEN_NAME_BRANCH_PATTERNS = [
    (re.compile(r"\.(MethodName|TypeName|DeclaringTypeName|AssemblyName|FullName|SimpleName)\s*(==|!=)\s*\"([^\"]+)\""), "按名称字符串分支"),
    (re.compile(r"\.(MethodName|TypeName|DeclaringTypeName|AssemblyName|FullName|SimpleName)\s*\.\s*(Equals|StartsWith|EndsWith|Contains)\s*\(\s*\"([^\"]+)\""), "按名称字符串匹配分支"),
    (re.compile(r"\b(method|type|owner|declaringType|assembly)\.(Name|FullName|Namespace|Assembly)\s*(==|!=)\s*\"([^\"]+)\""), "按方法/类型/程序集名分支"),
    (re.compile(r"\b(method|type|owner|declaringType|assembly)\.(Name|FullName|Namespace|Assembly)\s*\.\s*(Equals|StartsWith|EndsWith|Contains)\s*\(\s*['\"]([^'\"]+)['\"]"), "按方法/类型/程序集名匹配分支"),
    (re.compile(r"\.(Address|Entry|Site|Target|Va|Rva)\s*(==|!=)\s*0x[0-9a-fA-F]{4,}\b"), "按硬编码地址分支"),
]

# Output 整块抄自旧版，直接操作 Cecil/ILSpy 类型系统，允许 BCL (System.*) 与 ECMA-335/编译器特殊名，但仍严禁业务/样本名与硬编码地址分支。
OUTPUT_ALLOWED_NAMES = re.compile(r"^(System(\.|$)|\.ctor$|\.cctor$|<)")

for proj, cs_file in iter_cs_files(ARCH_FREE_PROJECTS):
    rel = cs_file.relative_to(root)
    is_output = proj == "Cpp2CS.Output"
    is_output_decompile = is_output and "Decompile" in rel.parts
    # Filename check (Rule 2)
    path_tokens = set(split_ident_tokens(cs_file.stem))
    # Also check subdirectory names inside the project
    for part in cs_file.relative_to(root / "src" / proj).parts[:-1]:
        path_tokens.update(split_ident_tokens(part))
    hit_tokens = sorted(path_tokens & FORBIDDEN_FILENAME_TOKENS)
    if hit_tokens:
        add_violation(rel, 1, 2, f"文件名或目录包含平台/架构词: {', '.join(hit_tokens)}")

    lines = strip_comments_preserve_lines(cs_file.read_text(encoding="utf-8"))
    for lineno, line in enumerate(lines, start=1):
        for pat, desc in FORBIDDEN_CODE_PATTERNS:
            if pat.search(line):
                add_violation(rel, lineno, 2, f"{desc}: {line.strip()}")
        for pat, desc in FORBIDDEN_REG_PATTERNS:
            if pat.search(line):
                add_violation(rel, lineno, 3, f"{desc}: {line.strip()}")
        if not is_output_decompile:
            for pat, desc in FORBIDDEN_INSN_COUNT_PATTERNS:
                if pat.search(line):
                    add_violation(rel, lineno, 4, f"{desc}: {line.strip()}")
        for pat, desc in FORBIDDEN_NAME_BRANCH_PATTERNS:
            for m in pat.finditer(line):
                if is_output and m.lastindex and m.lastindex >= 3 and OUTPUT_ALLOWED_NAMES.match(m.group(m.lastindex)):
                    continue
                add_violation(rel, lineno, 5, f"{desc}: {line.strip()}")


# --- Rule 6: Catalog recognizers must have catalog entries with provenance (出处) ---
catalog_dir = root / "catalog"
catalog_entries: Dict[str, Tuple[Path, int, bool]] = {}  # id -> (rel_path, line, has_source)

if catalog_dir.is_dir():
    for md in sorted(catalog_dir.rglob("*.md")):
        rel = md.relative_to(root)
        lines = md.read_text(encoding="utf-8").splitlines()
        cur_id: str | None = None
        cur_line = 0
        cur_has_source = False

        def flush_entry() -> None:
            if cur_id is None:
                return
            if cur_id in catalog_entries:
                add_violation(rel, cur_line, 6, f"目录项 id 重复: {cur_id}")
            catalog_entries[cur_id] = (rel, cur_line, cur_has_source)
            if not cur_has_source:
                add_violation(rel, cur_line, 6, f"目录项 {cur_id} 缺少出处")

        for lineno, raw in enumerate(lines, start=1):
            m_id = re.match(r"^\s*id\s*:\s*([A-Za-z0-9._-]+)\s*$", raw)
            if m_id:
                flush_entry()
                cur_id = m_id.group(1)
                cur_line = lineno
                cur_has_source = False
                continue
            if cur_id is not None and re.match(r"^\s*出处\s*:\s*\S+", raw):
                cur_has_source = True
        flush_entry()

catalog_src = root / "src" / "Cpp2CS.Catalog"
if catalog_src.is_dir():
    id_prop_re = re.compile(r'\b(?:Id|CatalogId)\s*(?:=>|=)\s*"([^"]+)"')
    class_re = re.compile(r"\b(?:public|internal)\s+(?:sealed\s+)?class\s+(\w+)")
    for cs_file in sorted(catalog_src.rglob("*.cs")):
        if any(part in ("bin", "obj") for part in cs_file.parts):
            continue
        rel = cs_file.relative_to(root)
        # Skip registry/root files directly under src/Cpp2CS.Catalog/ only if not a recognizer class
        lines = strip_comments_preserve_lines(cs_file.read_text(encoding="utf-8"))
        text = "\n".join(lines)
        ids = [(lineno, m.group(1)) for lineno, l in enumerate(lines, start=1) for m in id_prop_re.finditer(l)]
        is_in_family_dir = cs_file.parent != catalog_src
        if is_in_family_dir and not ids:
            m_cls = class_re.search(text)
            cls_name = m_cls.group(1) if m_cls else cs_file.stem
            add_violation(rel, 1, 6, f"识别器 {cls_name} 未声明目录项 id")
        for lineno, cid in ids:
            if cid not in catalog_entries:
                add_violation(rel, lineno, 6, f"识别器引用的目录项 id '{cid}' 在 catalog/ 中不存在")

# --- Rule 7: Kernel logic must not inspect diagnostic .Reason strings ---
reason_check_re = re.compile(r"\.Reason\s*\.\s*(?:StartsWith|EndsWith|Contains)\b")
for _, cs_file in iter_cs_files(["Cpp2CS.Kernel"]):
    rel = cs_file.relative_to(root)
    lines = strip_comments_preserve_lines(cs_file.read_text(encoding="utf-8"))
    for lineno, line in enumerate(lines, start=1):
        if reason_check_re.search(line):
            add_violation(rel, lineno, 7, "Kernel 不允许按诊断文字 .Reason 做 StartsWith/EndsWith/Contains 判断")

if violations:
    for v in violations:
        print(v)
    sys.exit(1)

sys.exit(0)
PY
