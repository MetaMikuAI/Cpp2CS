#!/usr/bin/env python3
"""
J3 模板命中一致裁判（设计图纸第 8 节）：
比较两个 recover 输出目录的 rules.jsonl，按 (method, catalogId) 统计 Applied 次数，
输出完全一致数、差异清单（含按模板族筛选）。
"""
import argparse
import collections
import json
import sys
from pathlib import Path


def load_applied_counts(recover_dir: Path, family_prefix: str | None = None, include_builtin: bool = False):
    rules_path = recover_dir / "rules.jsonl"
    if not rules_path.is_file():
        raise FileNotFoundError(f"找不到 {rules_path}")

    counts: dict[tuple[str, str], int] = collections.Counter()
    methods_seen: set[str] = set()
    rules_seen: set[str] = set()
    rejected: dict[tuple[str, str], list[str]] = collections.defaultdict(list)

    with rules_path.open("r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            row = json.loads(line)
            method = row.get("method", "")
            rule = row.get("Rule", "")
            code = row.get("Code", "") or row.get("status", "")
            if not rule:
                continue
            if not include_builtin and rule.startswith("builtin."):
                continue
            if family_prefix and not rule.startswith(family_prefix):
                continue
            methods_seen.add(method)
            rules_seen.add(rule)
            if code == "Applied":
                counts[(method, rule)] += 1
            elif code in ("Rejected", "Blocked", "Conflict"):
                rejected[(method, rule)].append(row.get("Detail", ""))

    return counts, methods_seen, rules_seen, rejected


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dir_a", type=Path, help="基准构建的 recover 输出目录（如 arm64）")
    parser.add_argument("dir_b", type=Path, help="对比构建的 recover 输出目录（如 x86_64 或 win64）")
    parser.add_argument("--prefix", default=None, help="仅比较指定前缀的模板 id（如 f1.、f2.、f3.）")
    parser.add_argument("--include-builtin", action="store_true", help="包含 builtin.* 内建识别器")
    parser.add_argument("--output", type=Path, default=None, help="可选输出差异 TSV 文件")
    args = parser.parse_args()

    counts_a, _, rules_a, rej_a = load_applied_counts(args.dir_a, args.prefix, args.include_builtin)
    counts_b, _, rules_b, rej_b = load_applied_counts(args.dir_b, args.prefix, args.include_builtin)

    all_keys = sorted(set(counts_a.keys()) | set(counts_b.keys()))
    same = 0
    diff_rows = []
    by_rule_a: dict[str, int] = collections.Counter()
    by_rule_b: dict[str, int] = collections.Counter()
    by_rule_same: dict[str, int] = collections.Counter()
    by_rule_diff: dict[str, int] = collections.Counter()

    for method, rule in all_keys:
        ca = counts_a.get((method, rule), 0)
        cb = counts_b.get((method, rule), 0)
        by_rule_a[rule] += ca
        by_rule_b[rule] += cb
        if ca == cb:
            same += 1
            by_rule_same[rule] += 1
        else:
            by_rule_diff[rule] += 1
            diff_rows.append((method, rule, ca, cb))

    total = len(all_keys)
    pct = (100.0 * same / total) if total else 100.0
    print(f"J3 模板命中对比（前缀: {args.prefix or '全部 Catalog'}）")
    print(f"配对 (方法, 模板): {total}，完全一致: {same}/{total} ({pct:.1f}%)，差异: {len(diff_rows)}")
    print(f"总命中次数: A={sum(counts_a.values())}，B={sum(counts_b.values())}")
    print(f"拒绝条目数: A={sum(len(v) for v in rej_a.values())}，B={sum(len(v) for v in rej_b.values())}")
    print()
    all_rules = sorted(set(rules_a) | set(rules_b) | set(by_rule_a) | set(by_rule_b))
    for rule in all_rules:
        s = by_rule_same[rule]
        d = by_rule_diff[rule]
        print(f"  {rule:<30} A={by_rule_a[rule]:4d}  B={by_rule_b[rule]:4d}  方法一致={s}/{s+d}")

    if diff_rows:
        print()
        print("差异明细（方法\t模板\tA次数\tB次数）:")
        for method, rule, ca, cb in diff_rows:
            print(f"  DIFF\t{method}\t{rule}\t{ca}\t{cb}")

    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with args.output.open("w", encoding="utf-8") as out:
            out.write("status\tmethod\trule\tcount_a\tcount_b\n")
            for method, rule in all_keys:
                ca = counts_a.get((method, rule), 0)
                cb = counts_b.get((method, rule), 0)
                st = "SAME" if ca == cb else "DIFF"
                out.write(f"{st}\t{method}\t{rule}\t{ca}\t{cb}\n")

    return 0


if __name__ == "__main__":
    sys.exit(main())
