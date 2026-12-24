#!/usr/bin/env python3
"""Write docs/shared-lemmas.md: every shared lemma file with one line on what it is about.

    python3 scripts/lemma_index.py            write the page
    python3 scripts/lemma_index.py --check    exit 1 if the page is out of date, or a file has no description

The line comes from the file itself: the first `/-! ... -/` comment, its heading, or its first
sentence if it has none.  So a new file needs no edit of the page, only a good comment at its top.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAGE = ROOT / "docs" / "shared-lemmas.md"
COMMENT = re.compile(r"/-!\s*(.*?)\s*-/", re.S)
SKIP = {"RetiredCatalogue.lean", "RetiredStatements.lean"}


def describe(text: str) -> str:
    """The heading of a module's first comment, or its first sentence if it has no heading."""
    if not (m := COMMENT.search(text)):
        return ""
    heading, rest = "", m[1]
    if rest.startswith("#"):
        heading, _, rest = rest.partition("\n")
        heading = heading.lstrip("# ").rstrip(".")
    paragraph = " ".join(rest.strip().split("\n\n")[0].split())
    line = heading or re.split(r"(?<=[.:]) (?=[A-Z`*])", paragraph, maxsplit=1)[0].rstrip(":")
    line = line.replace("|", "\\|").rstrip(".")
    return line if line.endswith(".)") else line + "."


def rows(paths: list[Path], root: Path = ROOT) -> list[tuple[str, str]]:
    return [(str(p.relative_to(root)), describe(p.read_text(encoding="utf-8"))) for p in paths]


def page() -> tuple[str, list[str]]:
    toolkit = [p for p in sorted((ROOT / "OSR/Toolkit").glob("*.lean")) if p.name not in SKIP]
    checks = sorted((ROOT / "OSR/Toolkit").glob("*/*.lean"))
    sections = [p for p in sorted((ROOT / "OSR/Rubi").glob("C*/S*/**/*.lean"))
                if "Lemmas" in p.relative_to(ROOT / "OSR/Rubi").as_posix()]
    out = ["# Shared lemmas", "",
           "<!-- Written by scripts/lemma_index.py from the comments at the top of the files; do not edit. -->", "",
           "Where to look before you write a lemma, and where to put a new one: general lemmas go in a small file of",
           "`OSR/Toolkit` named by its subject, lemmas for one section in its `Lemmas` files, and lemmas about the",
           "statement of a rule in the `RuleLemmas` file of its section ([core v2](core-v2.md), section 8).", ""]
    missing = []
    for title, files in (("General lemmas", toolkit), ("Lemmas of a section or a chapter", sections),
                         ("Checks at sample points", checks)):
        out += [f"## {title}", "", "| File | About |", "|---|---|"]
        for name, about in rows(files):
            if len(about) < 2:
                missing.append(name)
            short = name.removeprefix("OSR/Toolkit/").removeprefix("OSR/Rubi/")
            out.append(f"| [`{short}`](https://github.com/Sharom-Labs/OSR-Lean/blob/main/{name}) | {about} |")
        out.append("")
    return "\n".join(out), missing


def main(argv: list[str]) -> int:
    text, missing = page()
    if missing:
        print("no description (add a `/-! ... -/` comment at the top):", *missing, sep="\n  ")
    if "--check" in argv:
        old = PAGE.read_text(encoding="utf-8") if PAGE.exists() else ""
        if old != text:
            print(f"{PAGE.relative_to(ROOT)} is out of date: run python3 scripts/lemma_index.py")
        return 1 if missing or old != text else 0
    PAGE.write_text(text, encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
