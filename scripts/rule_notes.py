"""Read and write data/rule-notes.tsv, the notes (findings) of the Integration rules.

A note says how the statement was made: how a Rubi construct is read, which test is read as
satisfied, what a variant adds.  The exporter puts a rule's notes before the docstrings of its
counterexamples in the rule's `findings`.  Tab-separated: `#` lines are comments; a line
`=<key><TAB><text>` defines a text shared by several rules; any other line is a rule id and its
notes in order, each `=<key>` or the text itself.
"""
from __future__ import annotations

import collections
from pathlib import Path

PATH = Path(__file__).resolve().parent.parent / "data" / "rule-notes.tsv"
HEADER = ("# Notes (findings) of the Integration rules; format in scripts/rule_notes.py. "
          "Read by scripts/Export.lean.\n")


def read(path: Path = PATH) -> dict[str, list[str]]:
    shared, notes = {}, {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line or line.startswith("#"):
            continue
        head, *cells = line.split("\t")
        if head.startswith("="):
            shared[head] = cells[0]
        else:
            notes[head] = [shared[c] if c.startswith("=") else c for c in cells]
    return notes


def render(notes: dict[str, list[str]], old: dict[str, str] | None = None) -> str:
    """The file's text. `old` (text -> key) keeps the keys in use, so that adding a rule adds
    lines and changes none."""
    old = dict(old or {})
    count = collections.Counter(t for ts in notes.values() for t in ts)
    for ts in notes.values():
        for t in ts:
            if any(c in t for c in "\t\n") or t.startswith("="):
                raise ValueError(f"not a note: {t!r}")
            if count[t] > 1 and t not in old:
                old[t] = f"={max((int(k[1:]) for k in old.values()), default=0) + 1}"
    lines = [HEADER]
    lines += [f"{k}\t{t}\n" for t, k in sorted(old.items(), key=lambda x: int(x[1][1:]))]
    lines += ["\t".join([i] + [old.get(t, t) for t in ts]) + "\n" for i, ts in notes.items()]
    return "".join(lines)


def keys(path: Path = PATH) -> dict[str, str]:
    out = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith("="):
            k, t = line.split("\t")
            out[t] = k
    return out


def write(notes: dict[str, list[str]], path: Path = PATH) -> None:
    path.write_text(render(notes, keys(path) if path.exists() else None), encoding="utf-8")
