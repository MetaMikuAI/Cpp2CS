#!/usr/bin/env python3
"""J2: cross-platform consistency check between an ARM64 reference recover dir
and another platform's recover dir (e.g. x86_64 or win64).

Pairs methods by (assembly, declaring_type, method_name, signature) using the
emitted assembly metadata referenced by `publication.jsonl`:
1. Strict CIL digest comparison first.
2. For methods emitted cleanly on both platforms whose CIL digests differ:
   optionally invoke `Cpp2CS.Judge execute --csharp` with the other platform's
   recovered assembly against ARM64 native code (H6); `verified` counts as
   consistent.
3. Methods that have holes on ARM64 are reported separately as "无参照".
"""

from __future__ import annotations

import argparse
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Dict, List, Optional, Tuple

SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))

from j0 import MethodKey, format_key, is_emitted_clean, load_recover_dir  # noqa: E402


DEFAULT_ATTRIBUTED = SCRIPT_DIR / "j2-attributed.tsv"


AttributedKey = Tuple[str, str, str]  # (assembly, declaring_type.method_name, signature)


def to_attributed_key(key: MethodKey) -> AttributedKey:
    assembly, decl_type, method_name, signature = key
    target = f"{decl_type}.{method_name}" if decl_type else method_name
    return (assembly, target, signature)


def load_attributed_list(path: Optional[Path]) -> Dict[AttributedKey, str]:
    """Load attributed behavioral-difference entries (TSV: assembly, method, signature, reason)."""
    result: Dict[AttributedKey, str] = {}
    if path is None or not path.is_file():
        return result
    with path.open("r", encoding="utf-8") as f:
        for lineno, raw in enumerate(f, start=1):
            line = raw.rstrip("\r\n")
            if not line or line.lstrip().startswith("#"):
                continue
            cols = line.split("\t")
            if len(cols) >= 4:
                asm, method, sig, reason = cols[0].strip(), cols[1].strip(), cols[2].strip(), cols[3].strip()
                if asm == "assembly" and method == "method":
                    continue
                if not reason:
                    raise SystemExit(f"已归因清单 {path}:{lineno} 缺少原因列")
                result[(asm, method, sig)] = reason
            else:
                raise SystemExit(f"已归因清单 {path}:{lineno} 格式错误（需要 4 列：assembly\\tmethod\\tsignature\\treason）")
    return result


def load_emitted_index(recover_dir: Path) -> Dict[Tuple[str, int], Tuple[str, str]]:
    """Map (assembly, token_int) -> (entry_hex, method_display) from emitted.tsv."""
    emitted_path = recover_dir / "emitted.tsv"
    result: Dict[Tuple[str, int], Tuple[str, str]] = {}
    if not emitted_path.is_file():
        return result
    with emitted_path.open("r", encoding="utf-8") as f:
        for raw in f:
            line = raw.rstrip("\r\n")
            if not line:
                continue
            cols = line.split("\t")
            if len(cols) < 6:
                continue
            assembly = cols[0]
            entry_hex = cols[3]
            method_name = cols[4]
            try:
                token = int(cols[5], 16)
            except ValueError:
                continue
            result[(assembly, token)] = (entry_hex, method_name)
    return result


def run_judge_csharp(
    judge_dll: Path,
    arm64_so: Path,
    metadata: Path,
    other_dir: Path,
    assembly: str,
    rows: List[Tuple[MethodKey, str, str]],
    time_limit: float,
    cases: Optional[int],
) -> Dict[str, Tuple[str, str, str]]:
    """Execute Judge --csharp for a single assembly; returns entry_hex -> (verdict, detail, entered)."""
    asm_dll = other_dir / "assemblies" / assembly
    if not asm_dll.is_file():
        return {entry: ("uncheckable", f"缺少目标程序集 {asm_dll}", "0") for _, entry, _ in rows}
    asm_name = assembly[:-4] if assembly.lower().endswith(".dll") else assembly
    refs_dir = other_dir / "assemblies"

    verdicts: Dict[str, Tuple[str, str, str]] = {}
    with tempfile.TemporaryDirectory(prefix="cpp2cs-j2-") as tmp:
        tmp_path = Path(tmp)
        methods_tsv = tmp_path / "methods.tsv"
        exec_tsv = tmp_path / "exec.tsv"
        with methods_tsv.open("w", encoding="utf-8") as f:
            for _, entry_hex, method_display in rows:
                f.write(f"{entry_hex}\t{method_display}\n")

        cmd = [
            "dotnet",
            str(judge_dll),
            "execute",
            str(arm64_so),
            str(metadata),
            str(methods_tsv),
            "--output",
            str(exec_tsv),
            "--time-limit",
            str(time_limit),
            "--csharp",
            str(asm_dll),
            "--csharp-assembly",
            asm_name,
            "--csharp-references",
            str(refs_dir),
        ]
        if cases is not None:
            cmd.extend(["--cases", str(cases)])

        proc = subprocess.run(cmd, capture_output=True, text=True)
        if exec_tsv.is_file():
            with exec_tsv.open("r", encoding="utf-8") as f:
                for line in f:
                    cols = line.rstrip("\r\n").split("\t")
                    if len(cols) >= 3:
                        entry = cols[0].lower()
                        verdict = cols[2]
                        detail = cols[5] if len(cols) >= 6 else ""
                        verdicts[entry] = (verdict, detail, cols[6] if len(cols) > 6 else "0")
        elif proc.returncode != 0:
            err = (proc.stderr or proc.stdout).strip().splitlines()
            msg = err[-1] if err else f"Judge exit code {proc.returncode}"
            for _, entry_hex, _ in rows:
                verdicts[entry_hex.lower()] = ("checker-failed", msg, "0")
    return verdicts


def main() -> int:
    parser = argparse.ArgumentParser(
        description="J2: compare ARM64 recover output against another platform's recover output."
    )
    parser.add_argument("arm64_dir", type=Path, help="Reference ARM64 recover output directory")
    parser.add_argument("other_dir", type=Path, help="Target platform recover output directory")
    parser.add_argument("--assembly", help="Filter comparison to a single assembly name (e.g. Assembly.dll)")
    parser.add_argument("--judge", type=Path, help="Path to Cpp2CS.Judge.dll for --csharp equivalence checking (H6)")
    parser.add_argument("--arm64-so", type=Path, help="Path to ARM64 native binary (required with --judge)")
    parser.add_argument("--metadata", type=Path, help="Path to global-metadata.dat (required with --judge)")
    parser.add_argument("--time-limit", type=float, default=20.0, help="Per-method Judge time limit in seconds")
    parser.add_argument("--cases", type=int, default=None, help="Override Judge test case count")
    parser.add_argument(
        "--attributed",
        type=Path,
        default=DEFAULT_ATTRIBUTED,
        help="Optional TSV file of attributed behavioral differences (assembly, method, signature, reason)",
    )
    parser.add_argument("--no-attributed", action="store_true", help="Disable attributed behavioral-difference list")
    parser.add_argument("--output", type=Path, help="Optional TSV report output path")
    args = parser.parse_args()

    if args.judge is not None and (args.arm64_so is None or args.metadata is None):
        parser.error("--judge requires --arm64-so and --metadata")

    attributed = {} if args.no_attributed else load_attributed_list(args.attributed)

    arm64 = load_recover_dir(args.arm64_dir)
    other = load_recover_dir(args.other_dir)
    arm64_emitted = load_emitted_index(args.arm64_dir)

    if args.assembly:
        arm64 = {k: v for k, v in arm64.items() if k[0] == args.assembly}
        other = {k: v for k, v in other.items() if k[0] == args.assembly}

    strict_same: List[MethodKey] = []
    digest_diff: List[Tuple[MethodKey, dict, dict]] = []
    other_missing: List[Tuple[MethodKey, dict, Optional[dict]]] = []
    arm64_no_ref: List[MethodKey] = []

    all_keys = sorted(set(arm64.keys()) | set(other.keys()))
    for key in all_keys:
        a_rec = arm64.get(key)
        o_rec = other.get(key)
        a_clean = is_emitted_clean(a_rec)
        o_clean = is_emitted_clean(o_rec)

        if a_clean and o_clean:
            assert a_rec is not None and o_rec is not None
            if a_rec["cil"] == o_rec["cil"]:
                strict_same.append(key)
            else:
                digest_diff.append((key, a_rec, o_rec))
        elif a_clean and not o_clean:
            assert a_rec is not None
            other_missing.append((key, a_rec, o_rec))
        elif not a_clean and o_clean:
            arm64_no_ref.append(key)

    entered: Dict[MethodKey, str] = {}
    exec_verified: List[Tuple[MethodKey, str]] = []
    exec_attributed: List[Tuple[MethodKey, str, str, str]] = []
    exec_mismatch: List[Tuple[MethodKey, str, str]] = []
    exec_unresolved: List[Tuple[MethodKey, str, str]] = []

    if digest_diff:
        if args.judge is not None:
            by_asm: Dict[str, List[Tuple[MethodKey, str, str]]] = {}
            missing_meta: List[Tuple[MethodKey, str, str]] = []
            for key, a_rec, _ in digest_diff:
                asm = key[0]
                token = a_rec.get("token")
                pair = arm64_emitted.get((asm, token)) if isinstance(token, int) else None
                if pair is None:
                    entry = a_rec.get("entry")
                    method_disp = a_rec.get("method", "")
                    if isinstance(entry, str) and method_disp:
                        pair = (entry, method_disp)
                if pair is None:
                    missing_meta.append((key, "uncheckable", "ARM64 emitted.tsv 缺少入口或方法名"))
                    continue
                by_asm.setdefault(asm, []).append((key, pair[0], pair[1]))

            for key, verdict, detail in missing_meta:
                exec_unresolved.append((key, verdict, detail))

            for asm, rows in sorted(by_asm.items()):
                verdicts = run_judge_csharp(
                    args.judge,
                    args.arm64_so,
                    args.metadata,
                    args.other_dir,
                    asm,
                    rows,
                    args.time_limit,
                    args.cases,
                )
                for key, entry_hex, _ in rows:
                    verdict, detail, entered[key] = verdicts.get(entry_hex.lower(), ("missing-verdict", "对照器未返回该条目", "0"))
                    if verdict == "verified":
                        exec_verified.append((key, detail))
                    elif verdict == "mismatch":
                        akey = to_attributed_key(key)
                        if akey in attributed:
                            exec_attributed.append((key, attributed[akey], verdict, detail))
                        else:
                            exec_mismatch.append((key, verdict, detail))
                    else:
                        exec_unresolved.append((key, verdict, detail))
        else:
            for key, _, _ in digest_diff:
                exec_unresolved.append((key, "not-executed", "未提供 --judge，未做执行确认"))

    arm64_total = len(strict_same) + len(digest_diff) + len(other_missing)
    consistent = len(strict_same) + len(exec_verified)
    pct = (100.0 * consistent / arm64_total) if arm64_total > 0 else 0.0

    tsv_lines = ["status\tassembly\tmethod\tsignature\tdetail\tentered"]
    for key in strict_same:
        tsv_lines.append(f"严格相同\t{format_key(key)}\t\t{entered.get(key, '0')}")
    for key, detail in exec_verified:
        tsv_lines.append(f"经执行确认\t{format_key(key)}\t{detail}\t{entered.get(key, '0')}")
    for key, reason, verdict, detail in exec_attributed:
        tsv_lines.append(f"已归因差异\t{format_key(key)}\t{reason}（{verdict}: {detail}）\t{entered.get(key, '0')}")
    for key, verdict, detail in exec_mismatch:
        tsv_lines.append(f"行为不一致\t{format_key(key)}\t{verdict}: {detail}\t{entered.get(key, '0')}")
    for key, verdict, detail in exec_unresolved:
        tsv_lines.append(f"未能裁定\t{format_key(key)}\t{verdict}: {detail}\t{entered.get(key, '0')}")
    for key, _, o_rec in other_missing:
        reason = "另一平台未发布" if o_rec is None else ("另一平台有洞" if o_rec.get("hasUnrecovered") else "另一平台未写出 CIL")
        tsv_lines.append(f"另一平台未写出\t{format_key(key)}\t{reason}\t{entered.get(key, '0')}")
    for key in arm64_no_ref:
        tsv_lines.append(f"无参照\t{format_key(key)}\tARM64 有洞\t{entered.get(key, '0')}")

    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text("\n".join(tsv_lines) + "\n", encoding="utf-8")

    print(f"ARM64 参照写出数: {arm64_total}")
    print(f"一致: {consistent}/{arm64_total} ({pct:.1f}%)（严格相同 {len(strict_same)}，经执行确认 {len(exec_verified)}）")
    print(
        f"不一致/缺失: {len(exec_mismatch) + len(exec_attributed) + len(exec_unresolved) + len(other_missing)}"
        f"（执行 mismatch {len(exec_mismatch)}，已归因差异 {len(exec_attributed)}，未能裁定 {len(exec_unresolved)}，另一平台未写出 {len(other_missing)}）"
    )
    print(f"无参照（ARM64 有洞但另一平台写出）: {len(arm64_no_ref)}")
    print()
    for line in tsv_lines[1:]:
        print(line)

    return 1 if exec_mismatch else 0


if __name__ == "__main__":
    sys.exit(main())
