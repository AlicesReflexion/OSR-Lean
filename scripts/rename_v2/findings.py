#!/usr/bin/env python3
"""Give every moved counterexample theorem its finding as a docstring (core v2 layout).

    python3 scripts/rename_v2/findings.py EXPORT_DIR [--dry-run]

Before core v2 a counterexample's finding sat in the catalogue entry of its rule; the exporter
now reads it from the theorem's docstring and refuses a counterexample without one.  This takes
the findings from an export of the old layout (EXPORT_DIR: `integration.osr.json` and
`integration.fractional_powers.json`, for example `~/ws/osr-verify/generated`), finds for each
counterexample theorem the finding that names it (`… (Lean theorem <name>)`), or else the rule's
findings that start with `counterexample`, and writes it above the theorem under its new name
(`data/rename-v2-placement.tsv`).  A theorem that already has a docstring is left alone.
A theorem for which no finding was recorded gets a generic docstring saying so ("no finding
was recorded for it before core v2"), and is listed.
"""
from __future__ import annotations

import argparse
import collections
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def module_path(module: str) -> Path:
    return ROOT / (module.replace(".", "/") + ".lean")


def placement():
    out = {}
    for line in (ROOT / "data" / "rename-v2-placement.tsv").read_text().splitlines():
        if line.startswith("#"):
            continue
        old, new, module, kind, _ = line.split("\t")
        vis = old.split(".0.", 1)[1] if old.startswith("_private.") else old
        out[vis] = (new, module)
    return out


def counterexamples(export: Path):
    """(old theorem name, findings of its rule) for every counterexample in the export."""
    for name in ("integration.osr.json", "integration.fractional_powers.json"):
        p = export / name
        if not p.exists():
            continue
        data = json.loads(p.read_text())
        rules = data.get("rules") or data.get("records") or []
        for r in rules:
            findings = r.get("findings") or []
            for v in r.get("verification") or r.get("verifications") or []:
                if v.get("status") == "counterexample" and v.get("theorem"):
                    yield v["theorem"], findings


def choose(theorem: str, findings: list[str]) -> str | None:
    short = theorem.rsplit(".", 1)[-1]
    named = [f for f in findings if re.search(r"\b" + re.escape(short) + r"\b", f)]
    if named:
        return " ".join(named)
    cx = [f for f in findings if f.startswith("counterexample")]
    return " ".join(cx) if cx else None


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("export", type=Path)
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args()
    place = placement()
    edits = collections.defaultdict(list)
    missing = []
    for old, findings in counterexamples(args.export):
        if old not in place:
            missing.append(f"{old}: not in the placement")
            continue
        new, module = place[old]
        text = choose(old, findings)
        if not text:
            # no finding was recorded: say so, honestly, so the theorem is found by this phrase
            dom = "ℝ" if old.endswith("_real") else "ℂ"
            text = (f"counterexample over {dom}: the witness is in the proof (no finding was "
                    "recorded for it before core v2).")
            missing.append(f"{new}: no finding (generic docstring)")
        edits[module].append((new.rsplit(".", 1)[-1], text))
    done = 0
    for module, items in edits.items():
        path = module_path(module)
        if not path.exists():
            missing.append(f"{module}: no file")
            continue
        src = path.read_text()
        lines = src.split("\n")
        for short, text in items:
            pat = re.compile(r"^(?:@\[[^\]]*\]\s*)*theorem\s+" + re.escape(short) + r"\b")
            idx = next((i for i, l in enumerate(lines) if pat.match(l)), None)
            if idx is None:
                missing.append(f"{module}.{short}: declaration not found")
                continue
            # the docstring goes right before the theorem (and its attributes), after any
            # `set_option … in` lines
            j = idx
            while j > 0 and re.match(r"^@\[.*\]\s*$", lines[j - 1]):
                j -= 1
            if j > 0 and lines[j - 1].rstrip().endswith("-/"):
                continue
            doc = text.replace("-/", "- /")
            lines.insert(j, f"/-- {doc} -/")
            done += 1
        if not args.dry_run:
            path.write_text("\n".join(lines))
    print(f"docstrings written: {done}; without a finding: {len(missing)}")
    for m in missing[:30]:
        print("  " + m)
    return 0


if __name__ == "__main__":
    sys.exit(main())
