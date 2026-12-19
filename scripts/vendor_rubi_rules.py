#!/usr/bin/env python3
"""Vendor a Rubi rule list into data/.

Reads a rules directory of the OSR draft conversion of Rubi (MIT): `rules/`
of OpenSymbolicRules/Integration for `data/rubi-rules.tsv`, or
`editions/rubi-4.17.3.0/rules/` for `data/rubi-release-rules.tsv`. Writes one
tab-separated line per converted rule: section path, rule number (the
conversion's rule id within the section, which legacy ids use; in the release
edition it is Rubi's own rule number), Rubi version, and the pattern,
conditions, and result in Mathematica FullForm.
Run it only to refresh the vendored copy; the status inventory reads the
TSV, not the conversion. Standard library only; deterministic.

    python3 scripts/vendor_rubi_rules.py RULES_DIR [--out data/rubi-rules.tsv]
    python3 scripts/vendor_rubi_rules.py EDITION_RULES_DIR --out data/rubi-release-rules.tsv
"""

from __future__ import annotations

import argparse
import json
import pathlib

HEADER = ["section", "rule", "rubi_version", "pattern", "conditions", "result"]


def full_form(x) -> str:
    if isinstance(x, list):
        if not x:
            return "{}"
        head, *args = x
        inner = ", ".join(full_form(a) for a in args)
        return "{" + inner + "}" if head == "List" else f"{full_form(head)}[{inner}]"
    if isinstance(x, bool):
        return "True" if x else "False"
    if isinstance(x, (int, float)):
        return repr(x)
    s = str(x)
    if any(c in s for c in "\t\n"):
        raise ValueError(f"unexpected whitespace in atom {s!r}")
    return s


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("rules", type=pathlib.Path, help="rules/ directory of the Rubi conversion")
    ap.add_argument("--out", type=pathlib.Path,
                    default=pathlib.Path(__file__).resolve().parent.parent / "data" / "rubi-rules.tsv")
    a = ap.parse_args(argv)

    lines = []
    for f in sorted(a.rules.rglob("*.json")):
        if f.name == "meta.json":
            continue
        for rule in json.loads(f.read_text(encoding="utf-8")).get("rules", []):
            for src in rule["provenance"]["sources"]:
                if src.get("name") != "Rubi":
                    continue
                path = src["locator"].rpartition("#")[0]
                path = path[:-2] if path.endswith(".m") else path
                lines.append((path, int(rule["id"]), src.get("version", ""),
                              full_form(rule.get("pattern")),
                              "{" + ", ".join(full_form(c) for c in rule.get("constraints") or []) + "}",
                              full_form(rule.get("result"))))
    lines = sorted(set(lines))
    a.out.parent.mkdir(parents=True, exist_ok=True)
    with a.out.open("w", encoding="utf-8", newline="\n") as out:
        out.write("\t".join(HEADER) + "\n")
        for row in lines:
            out.write("\t".join(str(v) for v in row) + "\n")
    print(f"{len(lines):,} rules, {len({(p, n) for p, n, *_ in lines}):,} distinct addresses -> {a.out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
