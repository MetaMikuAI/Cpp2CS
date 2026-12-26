#!/usr/bin/env bash
# 红灯检查：工程引用白名单、内核与机器层架构隔离、内核与输出无样本特判、
# 对照器独立性、源码注释无过程用语、规模与平台读取只降不升。全部通过时无输出并退出 0。
#
#   scripts/redlight.sh            检查；超过上限时列出那一项的所在行
#   scripts/redlight.sh --counts   列出各项现在的数与上限
#   scripts/redlight.sh --tighten  把 redlight-limits.tsv 里高于现状的上限降到现状（不会调高）
#
# 上限在 scripts/redlight-limits.tsv。确有理由要调高时手工改那一行，理由写进提交说明。
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

python3 - "$root" "${1:-}" <<'PY'
import os
import re
import sys
from pathlib import Path

root = Path(sys.argv[1]).resolve()
findings = []


def add(rule, path, line, message):
    try:
        shown = path.relative_to(root).as_posix()
    except ValueError:
        shown = str(path)
    findings.append(f"规则{rule} {shown}:{line}: {message}")


def source_files(base):
    if not base.exists():
        return []
    result = []
    for path in sorted(base.rglob("*.cs")):
        parts = path.relative_to(base).parts
        if any(part in ("bin", "obj") for part in parts):
            continue
        result.append(path)
    return result


def scan_lines(paths, matchers):
    for path in paths:
        text = path.read_text(encoding="utf-8", errors="replace")
        for number, line in enumerate(text.splitlines(), 1):
            for label, pattern in matchers:
                for match in pattern.finditer(line):
                    yield path, number, label, match.group(0)


# 规则 1：工程引用白名单。
ALL_SRC = {
    "Cpp2CS.Image", "Cpp2CS.Model", "Cpp2CS.Runtime", "Cpp2CS.Ir", "Cpp2CS.Managed",
    "Cpp2CS.Input", "Cpp2CS.Contracts", "Cpp2CS.Machine", "Cpp2CS.Facts",
    "Cpp2CS.Front.Arm64", "Cpp2CS.Front.X64", "Cpp2CS.Kernel", "Cpp2CS.Output",
    "Cpp2CS.Host", "Cpp2CS.Pipeline", "Cpp2CS.Cli",
}
FRONT_ALLOWED = {
    "Cpp2CS.Image", "Cpp2CS.Model", "Cpp2CS.Runtime", "Cpp2CS.Ir",
    "Cpp2CS.Contracts", "Cpp2CS.Machine", "Cpp2CS.Facts",
}
HOST_ALLOWED = FRONT_ALLOWED | {
    "Cpp2CS.Input", "Cpp2CS.Front.Arm64", "Cpp2CS.Front.X64",
}
WHITELIST = {
    "Cpp2CS.Image": set(),
    "Cpp2CS.Model": {"Cpp2CS.Image"},
    "Cpp2CS.Runtime": {"Cpp2CS.Model"},
    "Cpp2CS.Ir": {"Cpp2CS.Model", "Cpp2CS.Runtime"},
    "Cpp2CS.Managed": {"Cpp2CS.Model", "Cpp2CS.Ir", "Cpp2CS.Runtime"},
    "Cpp2CS.Input": {"Cpp2CS.Image", "Cpp2CS.Model", "Cpp2CS.Runtime"},
    "Cpp2CS.Contracts": {"Cpp2CS.Image", "Cpp2CS.Model", "Cpp2CS.Runtime", "Cpp2CS.Ir"},
    "Cpp2CS.Machine": {"Cpp2CS.Image", "Cpp2CS.Model", "Cpp2CS.Runtime", "Cpp2CS.Ir", "Cpp2CS.Contracts"},
    "Cpp2CS.Facts": {"Cpp2CS.Image", "Cpp2CS.Model", "Cpp2CS.Runtime", "Cpp2CS.Ir", "Cpp2CS.Contracts", "Cpp2CS.Machine"},
    "Cpp2CS.Front.Arm64": FRONT_ALLOWED,
    "Cpp2CS.Front.X64": FRONT_ALLOWED,
    "Cpp2CS.Kernel": FRONT_ALLOWED | {"Cpp2CS.Managed"},
    "Cpp2CS.Output": {"Cpp2CS.Model", "Cpp2CS.Ir", "Cpp2CS.Managed", "Cpp2CS.Facts", "Cpp2CS.Runtime"},
    "Cpp2CS.Host": HOST_ALLOWED,
    "Cpp2CS.Pipeline": ALL_SRC,
    "Cpp2CS.Cli": ALL_SRC,
}
JUDGE_ALLOWED = HOST_ALLOWED | {"Cpp2CS.Host", "Cpp2CS.Managed"}


def project_references(csproj):
    text = csproj.read_text(encoding="utf-8-sig")
    for match in re.finditer(r'<ProjectReference\b[^>]*?\bInclude\s*=\s*"([^"]+)"', text, re.S):
        line = text.count("\n", 0, match.start(1)) + 1
        yield match.group(1), line


def check_project(csproj, allowed, judge=False):
    name = csproj.stem
    for include, line in project_references(csproj):
        target = Path(os.path.normpath(str(csproj.parent / include.replace("\\", "/"))))
        try:
            rel = target.resolve().relative_to(root)
        except ValueError:
            rel = target
        shown = rel.as_posix()
        if shown.startswith("third_party/"):
            continue
        if not shown.startswith("src/"):
            continue
        referenced = target.stem
        if judge and referenced in {"Cpp2CS.Kernel", "Cpp2CS.Output", "Cpp2CS.Pipeline", "Cpp2CS.Cli"}:
            add(4, csproj, line, f"对照器禁止引用 {referenced}")
        if referenced not in allowed:
            add(1, csproj, line, f"{name} 不允许引用 {referenced}")


for csproj in sorted((root / "src").glob("*/*.csproj")):
    name = csproj.stem
    if name not in WHITELIST:
        add(1, csproj, 1, f"工程 {name} 未登记在引用白名单")
        check_project(csproj, set())
    else:
        check_project(csproj, WHITELIST[name])

judge_csproj = root / "tests/Cpp2CS.Judge/Cpp2CS.Judge.csproj"
if judge_csproj.exists():
    check_project(judge_csproj, JUDGE_ALLOWED, judge=True)

# 规则 2：Kernel 与 Machine 无架构名与硬编码寄存器。
arch_matchers = [
    ("架构名 Arm64", re.compile(r"arm64", re.I)),
    ("架构名 AArch64", re.compile(r"aarch64", re.I)),
    ("架构名 A64", re.compile(r"(?<![A-Za-z0-9_])A64(?![A-Za-z0-9_])", re.I)),
    ("架构名 x86_64", re.compile(r"x86_64", re.I)),
    ("架构名 X64", re.compile(r"(?<![A-Za-z0-9_])X64(?![A-Za-z0-9_])", re.I)),
    ("架构名 Win64", re.compile(r"win64", re.I)),
    ("线程指针寄存器", re.compile(r"sysreg_tpidr_el0", re.I)),
    ("硬编码寄存器 Storage.Gpr", re.compile(r"Storage\s*\.\s*Gpr\s*\(")),
    ("硬编码寄存器 Storage.Vec", re.compile(r"Storage\s*\.\s*Vec\s*\(")),
]
for path, line, label, token in scan_lines(
    source_files(root / "src/Cpp2CS.Kernel") + source_files(root / "src/Cpp2CS.Machine"),
    arch_matchers,
):
    add(2, path, line, f"{label}：{token}")

# 规则 3：Kernel 与 Output 无样本方法名或地址常量特判。
sample_matchers = [
    ("样本标识", re.compile(r"Corpus\.Cases", re.I)),
    ("样本标识", re.compile(r"UniTask", re.I)),
    ("样本标识", re.compile(r"Sekai", re.I)),
    ("样本标识", re.compile(r"Mystia", re.I)),
    ("样本路径", re.compile(r"(?:/home/|/Users/|[A-Za-z]:\\|work(?:19|20)/|corpus[/\\]|samples[/\\])", re.I)),
]
ADDR_ID = r"(?:entryAddress|methodEntry|methodStart|targetAddress|entry|address|addr|start|target|pc)"
addr_forward = re.compile(
    r"(?i)(?<![A-Za-z0-9_])" + ADDR_ID + r"(?![A-Za-z0-9_])\s*(?:\bis\b|==|!=|<=|>=|<|>)\s*(0x[0-9A-Fa-f_]+)"
)
addr_reverse = re.compile(
    r"(?i)(0x[0-9A-Fa-f_]+)\s*(?:==|!=|<=|>=|<|>)\s*" + ADDR_ID + r"(?![A-Za-z0-9_])"
)
EXEMPT_ADDRESS_CONSTANTS = {
    "06000000", "7f800000", "7fc00000", "7ff0000000000000", "7ff8000000000000",
}


def exempt_address_constant(literal):
    digits = literal[2:].replace("_", "").lower()
    if digits in EXEMPT_ADDRESS_CONSTANTS:
        return True
    # ECMA 元数据表 token 掩码（如 0x06000000）。
    if len(digits) >= 8 and digits.endswith("000000") and digits[:-6] in {
        "01", "02", "04", "06", "0a", "0b", "1d", "1f", "70",
    }:
        return True
    # 全 0/全 f 组成的位掩码。
    if len(digits) >= 6 and set(digits) <= {"0", "f"} and "f" in digits and "0" in digits:
        return True
    return False


for base in (root / "src/Cpp2CS.Kernel", root / "src/Cpp2CS.Output"):
    for path in source_files(base):
        text = path.read_text(encoding="utf-8", errors="replace")
        for number, line in enumerate(text.splitlines(), 1):
            for label, pattern in sample_matchers:
                for match in pattern.finditer(line):
                    add(3, path, number, f"{label}：{match.group(0)}")
            for pattern in (addr_forward, addr_reverse):
                for match in pattern.finditer(line):
                    constant = match.group(1)
                    if not exempt_address_constant(constant):
                        add(3, path, number, f"方法入口地址常量特判：{match.group(0).strip()}")

# 规则 4：对照器不引用内核、输出、流水线与命令行工程。
judge_using = re.compile(
    r"\busing\s+(?:static\s+)?(?:[A-Za-z_][A-Za-z0-9_.]*\s*=\s*)?"
    r"Cpp2CS\.(?:Kernel|Output|Pipeline|Cli|Idioms|Recovery)(?:\b|\.)"
)
for path in source_files(root / "tests/Cpp2CS.Judge"):
    text = path.read_text(encoding="utf-8", errors="replace")
    for number, line in enumerate(text.splitlines(), 1):
        match = judge_using.search(line)
        if match:
            add(4, path, number, f"对照器禁止引用命名空间：{match.group(0)}")

# 规则 5：源码注释无过程用语。
def extract_comments(source):
    i = 0
    n = len(source)
    line = 1
    while i < n:
        ch = source[i]
        if ch == "\n":
            line += 1
            i += 1
            continue
        if ch == "/" and i + 1 < n and source[i + 1] == "/":
            end = source.find("\n", i)
            if end == -1:
                end = n
            yield line, source[i:end]
            i = end
            continue
        if ch == "/" and i + 1 < n and source[i + 1] == "*":
            end = source.find("*/", i + 2)
            if end == -1:
                end = n
                stop = n
            else:
                stop = end + 2
            segment = source[i:stop]
            yield line, segment
            line += segment.count("\n")
            i = stop
            continue
        if ch == '"':
            quotes = 1
            while i + quotes < n and source[i + quotes] == '"':
                quotes += 1
            if quotes >= 3:
                k = i + quotes
                while k < n:
                    if source[k] == '"':
                        run = 1
                        while k + run < n and source[k + run] == '"':
                            run += 1
                        if run >= quotes:
                            k += quotes
                            break
                        k += run
                        continue
                    if source[k] == "\n":
                        line += 1
                    k += 1
                i = k
                continue
            verbatim = i > 0 and source[i - 1] == "@"
            i += 1
            while i < n:
                c = source[i]
                if verbatim:
                    if c == '"':
                        if i + 1 < n and source[i + 1] == '"':
                            i += 2
                            continue
                        i += 1
                        break
                    if c == "\n":
                        line += 1
                    i += 1
                else:
                    if c == "\\":
                        i += 2
                        continue
                    if c == '"':
                        i += 1
                        break
                    if c == "\n":
                        line += 1
                    i += 1
            continue
        if ch == "'":
            i += 1
            while i < n:
                c = source[i]
                if c == "\\":
                    i += 2
                    continue
                if c == "'":
                    i += 1
                    break
                if c == "\n":
                    line += 1
                i += 1
            continue
        i += 1


process_matchers = [
    ("过程编号 attempt", re.compile(r"attempt-[0-9]+")),
    ("过程文档", re.compile(r"设计图纸")),
    ("过程文档", re.compile(r"工作清单")),
    ("过程文档", re.compile(r"验收手册")),
    ("过程文档", re.compile(r"规划清单")),
    ("过程文档", re.compile(r"计划书")),
    ("过程编号", re.compile(r"K[0-9]+\s*第")),
    ("过程编号", re.compile(r"第\s*[0-9]+\s*处")),
    ("过程编号", re.compile(r"(?<![A-Za-z0-9_])W[1-9](?![A-Za-z0-9_])")),
    ("过程编号", re.compile(r"(?<![A-Za-z0-9_])T[0-6]\.[0-9]+(?![A-Za-z0-9_])")),
    ("过程编号", re.compile(r"(?<![A-Za-z0-9_])P[0-9]+\.[0-9]+(?![A-Za-z0-9_])")),
    ("过程编号", re.compile(r"(?<![A-Za-z0-9_])J[0-7](?![A-Za-z0-9_])")),
    ("日期", re.compile(r"202[0-9]-[0-9]{2}-[0-9]{2}")),
    ("过程用语", re.compile(r"本轮")),
    ("过程用语", re.compile(r"上一轮")),
    ("过程用语", re.compile(r"轮次")),
    ("过程用语", re.compile(r"工单")),
]
f_id = re.compile(r"(?<![A-Za-z0-9_.:{])F[0-9]+(?![A-Za-z0-9_.}:])")
cjk = re.compile(r"[\u3400-\u9fff]")
float_width_ids = {"F16", "F32", "F64", "F128"}

for scope in ("src", "tests"):
    base = root / scope
    if not base.exists():
        continue
    for path in sorted(base.rglob("*.cs")):
        parts = path.relative_to(base).parts
        if any(part in ("bin", "obj") for part in parts) or "third_party" in parts:
            continue
        source = path.read_text(encoding="utf-8", errors="replace")
        for start_line, comment in extract_comments(source):
            for label, pattern in process_matchers:
                for match in pattern.finditer(comment):
                    line = start_line + comment[:match.start()].count("\n")
                    add(5, path, line, f"{label}：{match.group(0)}")
            for match in f_id.finditer(comment):
                if match.group(0) in float_width_ids:
                    continue
                line = start_line + comment[:match.start()].count("\n")
                line_text = comment.split("\n")[comment[:match.start()].count("\n")]
                if cjk.search(line_text):
                    add(5, path, line, f"过程编号：{match.group(0)}")

# 规则 6：规模与腰后的平台读取只降不升。腰指前端和机器层把函数交给规则表的那一刻，之后的代码不该再问平台。
kernel = root / "src/Cpp2CS.Kernel"
contracts = root / "src/Cpp2CS.Contracts"


def code_lines(paths):
    """去掉注释之后的 (文件, 行号, 内容)。"""
    for path in paths:
        text = path.read_text(encoding="utf-8", errors="replace")
        for number, line in enumerate(text.splitlines(), 1):
            yield path, number, re.sub(r"(?<!:)//.*$", "", line)


def public_members(path, kind, modifier=""):
    """合同类型的公开成员名。名字取自合同源码，新增或改名的成员自动算进来。"""
    text = path.read_text(encoding="utf-8-sig")
    body = text[text.index(kind):]
    ending = re.search(r"^}", body, re.M)
    body = body[:ending.end()] if ending else body
    names = set()
    for line in body.splitlines()[1:]:
        match = re.match("    " + modifier + r"[\w(][\w<>\[\]?,. ()]*?\b([A-Z]\w*)\s*(?:\(|\{|=>|=|;)", line)
        if match:
            names.add(match.group(1))
    return names


def member_pattern(names):
    return re.compile(r"(?<!UnknownKind)\.(?:" + "|".join(sorted(names)) + r")\b")


convention = public_members(contracts / "CallingConvention.cs", "public sealed class CallingConvention", r"public\s+")
stack_members = {n for n in convention if re.search(r"Stack|Home|RedZone|Shadow|ByValueCopy", n)}
exception_members = public_members(contracts / "ExceptionContract.cs", "public interface IExceptionContract") | {"ExceptionRegions", "HasExceptionRegions"}
if not stack_members or len(convention) < 20 or len(exception_members) < 6:
    add(6, contracts, 1, "没有从合同源码里读出成员名，检查 public_members 的写法")

kernel_files = source_files(kernel)
pass_files = source_files(kernel / "Idioms/Passes")
pipeline = kernel / "Idioms/IdiomPipeline.cs"
pipeline_lines = list(code_lines([pipeline]))
nested = [(p, n, name) for p, n, line in pipeline_lines if re.match(r'\s*"[a-z]', line) for name in re.findall(r'"([a-z][\w.@-]*)"', line)]


def places(paths, pattern):
    return [(p, n, line.strip()) for p, n, line in code_lines(paths) if pattern.search(line)]


# 名字 → 命中的位置，或只有一个数。
measured = {
    "规则表条数": [(p, n, line.strip()) for p, n, line in pipeline_lines if re.match(r'\s*(?:new|Do)\("', line)],
    "规则表内的单独步骤": [x for x in nested if "@" not in x[2]],
    "规则在表外的重跑点": [x for x in nested if "@" in x[2]],
    "只跑第一轮的规则": [(p, n, line.strip()) for p, n, line in pipeline_lines if "Once: true" in line],
    "Passes 文件数": len(pass_files),
    "Passes 行数": sum(len(p.read_text(encoding="utf-8").splitlines()) for p in pass_files),
    "Kernel 行数": sum(len(p.read_text(encoding="utf-8").splitlines()) for p in kernel_files),
    "规则里展开定义不看写入": places(source_files(kernel / "Idioms"), re.compile(r"\.Expand\(|\.Full\(")),
    "内核自己改控制流": places(kernel_files, re.compile(r"\bnew Block\(|\bAddEdge\(|\bRemoveEdgeAt\(")),
    "腰后读栈布局": places(kernel_files, member_pattern(stack_members)),
    "腰后读约定寄存器表": places(kernel_files, member_pattern(convention - stack_members)),
    "腰后读寄存器库": places(kernel_files, re.compile(r"\bBank\.(?:Gpr|Vec|Flags)\b|\bStorage\.Slot\(")),
    "腰后读节与代码区域": places(kernel_files, re.compile(r"\.Sections\b|\.Section\(|\bCodeRegion\.|\.CodeSections\b")),
    "腰后读异常区间表": places(kernel_files, member_pattern(exception_members)),
    "腰后读 ABI 片": places(kernel_files, re.compile(r"\bAbiPiece\b|\.Pieces\b|\bPassing\.")),
    "Ir、Model、Facts 里的架构名": [(p, n, t) for p, n, _, t in scan_lines(
        source_files(root / "src/Cpp2CS.Ir") + source_files(root / "src/Cpp2CS.Model") + source_files(root / "src/Cpp2CS.Facts"), arch_matchers[:6])],
}
limits_path = root / "scripts/redlight-limits.tsv"
limits = {}
for line in limits_path.read_text(encoding="utf-8").splitlines() if limits_path.exists() else []:
    if line and not line.startswith("#"):
        name, limit = line.split("\t")
        limits[name] = int(limit)
sizes = {name: value if isinstance(value, int) else len(value) for name, value in measured.items()}
mode = sys.argv[2]
if mode == "--tighten":
    limits = {name: min(size, limits.get(name, size)) for name, size in sizes.items()}
    limits_path.write_text("# 只降不升的上限，用法见 redlight.sh 文件头\n" + "".join(f"{n}\t{v}\n" for n, v in limits.items()), encoding="utf-8")
if mode == "--counts":
    for name, size in sizes.items():
        print(f"{name}\t{size}\t上限 {limits.get(name, '没有')}")
for name, size in sizes.items():
    if name not in limits:
        add(6, limits_path, 1, f"没有登记上限：{name}（现在 {size}）")
    elif size > limits[name]:
        add(6, limits_path, 1, f"{name} {size}，超过上限 {limits[name]}")
        for path, line, text in measured[name] if not isinstance(measured[name], int) else []:
            print(f"    {path.relative_to(root).as_posix()}:{line}: {text[:160]}")
for name in limits.keys() - sizes.keys():
    add(6, limits_path, 1, f"多余的上限：{name}")

if findings:
    for finding in findings:
        print(finding)
    sys.exit(1)
sys.exit(0)
PY
