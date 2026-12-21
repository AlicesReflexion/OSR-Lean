#!/usr/bin/env python3
"""The slowest modules and declarations of a Lake build, from its log.

    python3 scripts/build_profile.py BUILD_LOG [--top N]

The library builds with the profiler on (`weakLeanArgs` in lakefile.toml), so a build log holds,
for every module Lake printed, the declarations that took over the trace threshold
(`[Elab.async] [12.3] ✅️ elaborating proof of X`, and `[Elab.command]` lines) and the module's
cumulative profile (`cumulative profiling times:` then `\tsimp 57s`, …).  Lake prints a module's
output after its `✔/⚠/✖ [i/N] Built M (time)` line.  This lists the slowest modules (Lake's
time), the slowest declarations, and, summed over the build, the time per category.
"""
from __future__ import annotations

import argparse
import collections
import re
import sys

HEADER = re.compile(r"^[✔⚠✖]\s+\[\d+/\d+\]\s+(?:Built|Building|Ran)\s+(\S+)(?:\s+\(([\d.]+)(ms|s|m)\))?")
DECL = re.compile(r"\[Elab\.(?:async|command|definition\.value)\]\s+\[([\d.]+)\]\s+(?:✅️|❌️|💥️)?\s*(.*)")
CUMULATIVE = re.compile(r"^\s+(.+?)\s+([\d.]+)(ms|s)\s*$")


def seconds(v: str, unit: str) -> float:
    x = float(v)
    return x / 1000 if unit == "ms" else x * 60 if unit == "m" else x


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("log")
    ap.add_argument("--top", type=int, default=15)
    args = ap.parse_args()
    modules: dict[str, float] = {}
    decls: list[tuple[float, str, str]] = []
    categories: collections.Counter = collections.Counter()
    module = "?"
    in_cumulative = False
    with open(args.log, errors="replace") as f:
        for line in f:
            line = line.rstrip("\n")
            m = HEADER.match(line)
            if m:
                module = m.group(1)
                if m.group(2):
                    modules[module] = seconds(m.group(2), m.group(3))
                in_cumulative = False
                continue
            if "cumulative profiling times:" in line:
                in_cumulative = True
                continue
            if in_cumulative:
                c = CUMULATIVE.match(line)
                if c:
                    categories[c.group(1)] += seconds(c.group(2), c.group(3))
                    continue
                in_cumulative = False
            d = DECL.search(line)
            if d:
                what = re.sub(r"^elaborating proof of\s+", "", d.group(2).strip())
                decls.append((float(d.group(1)), what, module))
    print(f"slowest modules ({len(modules)} timed):")
    for name, t in sorted(modules.items(), key=lambda x: -x[1])[:args.top]:
        print(f"  {t:8.1f} s  {name}")
    # a declaration can be reported at several levels (`Elab.async` within `Elab.command`)
    best: dict[tuple[str, str], float] = {}
    for t, name, mod in decls:
        best[(name, mod)] = max(t, best.get((name, mod), 0.0))
    decls = [(t, name, mod) for (name, mod), t in best.items()]
    print(f"\nslowest declarations ({len(decls)} over the trace threshold):")
    for t, name, mod in sorted(decls, reverse=True)[:args.top]:
        print(f"  {t:8.1f} s  {name}  ({mod})")
    if categories:
        total = sum(categories.values())
        print(f"\ntime per category, summed over modules ({total:,.0f} s):")
        for name, t in categories.most_common(args.top):
            print(f"  {t:8.1f} s  {100 * t / total:5.1f}%  {name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
