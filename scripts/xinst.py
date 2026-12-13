#!/usr/bin/env python3
"""K11 跨实例检查：把 recover 写出的开放泛型定义方法体，拿到注册表里该定义的每个原生实例入口上，
通过 Cpp2CS.Judge execute --csharp 与各实例自己的机器码做执行对照。

一份清单里同一泛型定义只能出现一次，因此按定义 (assembly, definitionToken) 分批执行，
每批按程序集分组调用对照器。不修改对照器。
"""

from __future__ import annotations

import argparse
import collections
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Dict, List, Optional, Tuple


InstanceRow = Tuple[str, str, str, str]  # (address, instance_name, assembly, def_token_hex)


def load_instances(path: Path) -> List[InstanceRow]:
    rows: List[InstanceRow] = []
    seen = set()
    with path.open("r", encoding="utf-8") as f:
        for raw in f:
            line = raw.rstrip("\r\n")
            if not line or line.startswith("#"):
                continue
            cols = line.split("\t")
            if len(cols) < 4:
                raise SystemExit(f"实例清单格式错误（需要 4 列）：{line}")
            row = (cols[0].lower(), cols[1], cols[2], cols[3].lower())
            if row not in seen:
                seen.add(row)
                rows.append(row)
    return rows


def main() -> int:
    ap = argparse.ArgumentParser(description="K11 泛型定义跨实例执行对照")
    ap.add_argument("recover_dir", type=Path, help="recover 输出目录（含 assemblies/ 与 generic-instances.tsv）")
    ap.add_argument("--binary", type=Path, required=True, help="目标平台原生二进制")
    ap.add_argument("--metadata", type=Path, required=True, help="global-metadata.dat")
    ap.add_argument("--judge", type=Path, required=True, help="Cpp2CS.Judge.dll 路径")
    ap.add_argument("--symbols", type=Path, default=None, help="可选的显式符号表（Windows 等平台）")
    ap.add_argument("--instances", type=Path, default=None, help="泛型实例清单（默认读 <recover_dir>/generic-instances.tsv）")
    ap.add_argument("--fact-cache-file", type=Path, default=None, help="可选的事实缓存文件")
    ap.add_argument("--output", type=Path, default=None, help="输出逐实例 TSV 路径")
    ap.add_argument("--time-limit", type=float, default=20.0, help="单方法墙钟上限（秒），默认 20")
    ap.add_argument("--cases", type=int, default=None, help="每方法种子数（默认沿用对照器默认 32）")
    ap.add_argument("--max-batches", type=int, default=0, help="最大批次数（0 为全部实例）")
    args = ap.parse_args()

    recover_dir = args.recover_dir.resolve()
    assemblies_dir = recover_dir / "assemblies"
    if not assemblies_dir.is_dir():
        raise SystemExit(f"缺少程序集目录：{assemblies_dir}")

    instances_path = args.instances.resolve() if args.instances else recover_dir / "generic-instances.tsv"
    if not instances_path.is_file():
        raise SystemExit(f"缺少泛型实例清单：{instances_path}")

    rows = load_instances(instances_path)
    if not rows:
        print("没有需要检查的泛型实例。")
        if args.output:
            args.output.write_text("", encoding="utf-8")
        return 0

    by_def: Dict[Tuple[str, str], List[InstanceRow]] = collections.defaultdict(list)
    for row in rows:
        by_def[(row[2], row[3])].append(row)
    for key in by_def:
        by_def[key].sort(key=lambda r: (int(r[0], 16), r[1]))

    max_len = max(len(v) for v in by_def.values())
    total_batches = min(max_len, args.max_batches) if args.max_batches > 0 else max_len
    dist = sorted(collections.Counter(min(len(v), 9) for v in by_def.values()).items())
    print(f"泛型定义 {len(by_def)} 个，注册实例入口 {len(rows)} 行，批次数 {total_batches}，实例数分布 {dist}", flush=True)

    results: List[Tuple[InstanceRow, int, List[str]]] = []
    with tempfile.TemporaryDirectory(prefix="cpp2cs-xinst-") as tmp:
        tmp_dir = Path(tmp)
        fact_cache = args.fact_cache_file.resolve() if args.fact_cache_file else tmp_dir / "facts.cache"

        for batch_idx in range(total_batches):
            by_asm: Dict[str, List[InstanceRow]] = collections.defaultdict(list)
            for (asm, _tok), insts in sorted(by_def.items()):
                if batch_idx < len(insts):
                    by_asm[asm].append(insts[batch_idx])

            for asm, batch_rows in sorted(by_asm.items()):
                dll_path = assemblies_dir / asm
                if not dll_path.is_file():
                    for r in batch_rows:
                        results.append((r, batch_idx, [r[0], r[1], "not-checkable", "0/0", "0.00", f"缺少程序集 {asm}"]))
                    continue

                list_path = tmp_dir / f"b{batch_idx}-{asm}.tsv"
                out_path = tmp_dir / f"b{batch_idx}-{asm}-exec.tsv"
                with list_path.open("w", encoding="utf-8") as f:
                    for r in batch_rows:
                        f.write("\t".join(r) + "\n")

                cmd = [
                    "dotnet",
                    str(args.judge.resolve()),
                    "execute",
                    str(args.binary.resolve()),
                    str(args.metadata.resolve()),
                    str(list_path),
                    "--fact-cache-file",
                    str(fact_cache),
                    "--output",
                    str(out_path),
                    "--time-limit",
                    str(args.time_limit),
                    "--csharp",
                    str(dll_path),
                    "--csharp-assembly",
                    dll_path.stem,
                    "--csharp-references",
                    str(assemblies_dir),
                ]
                if args.symbols:
                    cmd.extend(["--symbols", str(args.symbols.resolve())])
                if args.cases is not None:
                    cmd.extend(["--cases", str(args.cases)])

                proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False)
                if not out_path.is_file():
                    tail = (proc.stdout or "").strip()[-400:]
                    raise SystemExit(f"批 {batch_idx} {asm} 对照器未产生输出（退出码 {proc.returncode}）：\n{tail}")

                exec_lines = [l.rstrip("\r\n").split("\t") for l in out_path.read_text(encoding="utf-8").splitlines() if l.strip()]
                if len(exec_lines) != len(batch_rows):
                    raise SystemExit(f"批 {batch_idx} {asm} 输出行数不一致：输入 {len(batch_rows)}，输出 {len(exec_lines)}")

                counts = collections.Counter(l[2] for l in exec_lines)
                print(f"  批 {batch_idx} {asm} ({len(batch_rows)} 行): {dict(counts)}", flush=True)
                for r, line in zip(batch_rows, exec_lines):
                    results.append((r, batch_idx, line))

    inst_counts = collections.Counter(line[2] for _, _, line in results)
    per_def: Dict[Tuple[str, str], List[Tuple[InstanceRow, List[str]]]] = collections.defaultdict(list)
    for r, _, line in results:
        per_def[(r[2], r[3])].append((r, line))

    def_counts = collections.Counter()
    mismatches: List[Tuple[InstanceRow, List[str]]] = []
    checker_fails: List[Tuple[InstanceRow, List[str]]] = []
    for key, entries in sorted(per_def.items()):
        verdicts = {line[2] for _, line in entries}
        if "mismatch" in verdicts:
            def_counts["有实例 mismatch"] += 1
            for r, line in entries:
                if line[2] == "mismatch":
                    mismatches.append((r, line))
        elif "checker-failed" in verdicts:
            def_counts["有实例 checker-failed"] += 1
            for r, line in entries:
                if line[2] == "checker-failed":
                    checker_fails.append((r, line))
        elif verdicts == {"verified"}:
            def_counts["全部实例 verified"] += 1
        elif verdicts <= {"verified", "partial"}:
            def_counts["verified 和 partial"] += 1
        elif verdicts & {"verified", "partial"}:
            def_counts["部分实例可查（其余未写出/不可检查）"] += 1
        else:
            def_counts["全部实例未写出或不可检查"] += 1

    print(f"\n跨实例汇总（按实例，共 {len(results)} 行）：{dict(inst_counts)}")
    print(f"跨实例汇总（按定义，共 {len(per_def)} 个）：{dict(def_counts)}")
    if mismatches:
        print(f"\n发现 {len(mismatches)} 处跨实例 mismatch：")
        for r, line in mismatches:
            detail = line[5] if len(line) > 5 else ""
            print(f"  {r[0]} {r[1]} ({r[2]} {r[3]}) {line[3]} cov={line[4]} {detail}")
    if checker_fails:
        print(f"\n发现 {len(checker_fails)} 处跨实例 checker-failed：")
        for r, line in checker_fails:
            detail = line[5] if len(line) > 5 else ""
            print(f"  {r[0]} {r[1]} ({r[2]} {r[3]}) {detail}")

    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with args.output.open("w", encoding="utf-8") as f:
            f.write("address\tinstance\tassembly\tdefinitionToken\tbatch\tverdict\tpassed\tcoverage\tdetail\tentered\n")
            for r, bi, line in sorted(results, key=lambda x: (x[0][2], x[0][3], int(x[0][0], 16), x[0][1])):
                detail = line[5] if len(line) > 5 else ""
                f.write(f"{r[0]}\t{r[1]}\t{r[2]}\t{r[3]}\t{bi}\t{line[2]}\t{line[3]}\t{line[4]}\t{detail}\t{line[6] if len(line) > 6 else '0'}\n")

    return 1 if mismatches else 0


if __name__ == "__main__":
    raise SystemExit(main())
