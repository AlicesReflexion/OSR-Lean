#!/usr/bin/env python3
"""Write data/rule-notes.tsv: the findings of every rule that are not a counterexample's.

    python3 scripts/rename_v2/notes.py EXPORT_DIR

Before core v2 a rule's findings (how a Rubi construct was read, which test was read as satisfied,
what a strengthened variant adds, ...) sat in its catalogue entry.  A counterexample's finding is
now its theorem's docstring (findings.py); the others are kept here, as data the exporter reads.
EXPORT_DIR holds `integration.osr.json` of the old layout.  Left out: findings that describe a
counterexample, and those that only repeat a status (the exporter derives statuses from the
theorems).  Old declaration names are replaced by the new ones where the rename tables have them.

This was run once, for the core v2 layout.  New rules get their notes from
scripts/state_rubi_rules.py; notes of existing rules are edited by hand.
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import rule_notes  # noqa: E402

STATUS_ONLY = re.compile(
    r"^domain: proved over [ℝℂ] only; the (?:real|complex) domain is unproved\.$")
COUNTEREXAMPLE = re.compile(r"^(?:(?:real|complex|ℝ|ℂ|fractional[^:]*): )?counterexample")
NO_PROOF_YET = "; no proof or counterexample yet."


def renames() -> dict[str, str]:
    out = {}
    for f in ("rename-v2-placement.tsv", "rename-v2.tsv"):
        for line in (ROOT / "data" / f).read_text(encoding="utf-8").splitlines():
            c = line.split("\t")
            if not line.startswith("#") and len(c) > 1 and "." in c[0]:
                out[c[0]] = c[1]
    return out


def main(argv: list[str]) -> int:
    rules = json.loads((Path(argv[0]) / "integration.osr.json").read_text(encoding="utf-8"))["rules"]
    new = renames()
    notes, left = {}, set()

    def name(m: re.Match) -> str:
        if m.group(0) in new:
            return new[m.group(0)]
        left.add(m.group(0))
        return m.group(0)

    for r in rules:
        kept = []
        for f in r.get("findings", []):
            if COUNTEREXAMPLE.match(f) or STATUS_ONLY.match(f):
                continue
            if f.startswith("stated: ") and f.endswith(NO_PROOF_YET):
                f = f[:-len(NO_PROOF_YET)] + "."
            kept.append(re.sub(r"\bOSR(?:\.[A-Za-z_][\w']*)+", name, f))
        if kept:
            notes[r["id"]] = kept
    rule_notes.write(notes)
    print(f"{sum(map(len, notes.values()))} notes of {len(notes)} rules; "
          f"{len(left)} OSR names not in the rename tables: {sorted(left)[:20]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
