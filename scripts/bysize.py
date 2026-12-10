#!/usr/bin/env python3
"""按方法大小分档的写出率。

用法:
    bysize.py <recover 输出目录> [--assembly 程序集名] [--sample N --seed S --min-bytes B --out 清单.tsv]

读 recovery.jsonl（每个方法的原生字节数和洞）与 emitted.tsv（通过 ILVerify 写出的方法）。
"写出"= 在 emitted.tsv 里且没有洞。分四档报方法数、占字节、按个数与按字节的写出率，
以及洞的总数。--sample 从写出的方法里按固定种子抽样，写成 execute 命令用的清单。
"""
import argparse
import collections
import json
import random
import sys

BUCKETS = [(0, 100, "<100"), (100, 300, "100-300"), (300, 1000, "300-1000"), (1000, 1 << 62, ">1000")]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("recover_dir")
    ap.add_argument("--assembly")
    ap.add_argument("--sample", type=int)
    ap.add_argument("--seed", type=int, default=19)
    ap.add_argument("--min-bytes", type=int, default=0)
    ap.add_argument("--out")
    args = ap.parse_args()

    emitted = {}
    with open(f"{args.recover_dir}/emitted.tsv", encoding="utf-8") as f:
        for line in f:
            cols = line.rstrip("\n").split("\t")
            if len(cols) > 4:
                emitted[cols[3].lower()] = cols[4]

    stat = collections.OrderedDict((label, [0, 0, 0, 0]) for _, _, label in BUCKETS)
    holes = 0
    written = []
    with open(f"{args.recover_dir}/recovery.jsonl", encoding="utf-8") as f:
        for line in f:
            r = json.loads(line)
            if args.assembly and r.get("assembly") != args.assembly:
                continue
            size = r.get("bytes") or 0
            method_holes = r.get("holes") or []
            holes += len(method_holes)
            ok = r["address"].lower() in emitted and not method_holes
            for lo, hi, label in BUCKETS:
                if lo <= size < hi:
                    s = stat[label]
                    s[0] += 1
                    s[2] += size
                    if ok:
                        s[1] += 1
                        s[3] += size
            if ok:
                written.append((r["address"].lower(), emitted[r["address"].lower()], size))

    methods = sum(s[0] for s in stat.values())
    done = sum(s[1] for s in stat.values())
    total = sum(s[2] for s in stat.values())
    done_bytes = sum(s[3] for s in stat.values())
    if methods == 0 or total == 0:
        print("没有方法", file=sys.stderr)
        return 2
    print(f"方法 {methods}，写出 {done}（{100 * done / methods:.1f}%）；字节 {total}，写出 {done_bytes}（{100 * done_bytes / total:.2f}%）；洞 {holes}")
    print("档\t方法数\t占字节%\t写出\t按个数%\t按字节%")
    for label, s in stat.items():
        if s[0]:
            print(f"{label}\t{s[0]}\t{100 * s[2] / total:.1f}\t{s[1]}\t{100 * s[1] / s[0]:.1f}\t{100 * s[3] / s[2]:.1f}")

    if args.sample:
        pool = sorted(w for w in written if w[2] >= args.min_bytes)
        random.Random(args.seed).shuffle(pool)
        picked = sorted(pool[: args.sample])
        out = open(args.out, "w", encoding="utf-8") if args.out else sys.stdout
        for address, name, _ in picked:
            out.write(f"{address}\t{name}\n")
        if args.out:
            out.close()
            print(f"抽样 {len(picked)}/{len(pool)}（种子 {args.seed}，不小于 {args.min_bytes} 字节）→ {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
