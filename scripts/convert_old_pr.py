#!/usr/bin/env python3
"""Merge a pull request written for the earlier layout, converting it to the records layout.

    python3 scripts/convert_old_pr.py REF [--name NAME] [--pr N] [--no-commit]

Before the records layout, a pull request that added a section also appended to four shared
files: its records to `OSR/FractionalPower/Catalog.lean`, its v1 entries to `catalog` (and a
case to `catalog_wellFormed`) in `OSR/Integration.lean`, import lines to `OSR.lean`, and
`leanchecker` lines to the `check` recipe of `justfile`.  This script merges REF (the pull
request's head, e.g. after `git fetch origin +pull/N/head:pr-N`) into the current branch, keeps
the current branch's version of those four files, and writes what the pull request added to
them as a records module `OSR/Records/NAME.lean` (NAME defaults to the pull request's branch name
in CamelCase, `section-7-full-exponents` -> `Section7FullExponents`, read with `gh` when `--pr`
is given):

* the records it added to the fractional-power catalogue, in their order, in parts of 100;
* the `entries` lists it appended to the v1 catalogue, with a well-formedness theorem built
  from their `entries_wellFormed`.

Both lists are elaborated in the namespace and with the `open` commands of the file they came
from, so every name in them resolves as it did there.  Records that are already on the current
branch (for instance those of another pull request that REF contains) are left out.  The import
and check-list lines need no conversion: both lists are generated now (`scripts/aggregate.py`).

The merge base of REF and HEAD is the layout REF was written against.  The script stops, and
leaves the tree as it was, if the pull request changes the four files in any other way, if it
changes a record that the merge base already had and the current branch no longer has in the
same form, or if the merge conflicts in any other file.  A record of the merge base that the
pull request changes is changed in place in `OSR/FractionalPower/Catalog.lean`.
"""
from __future__ import annotations

import argparse
import difflib
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CATALOG = "OSR/FractionalPower/Catalog.lean"
INTEGRATION = "OSR/Integration.lean"
SHARED = ["OSR.lean", "justfile", CATALOG, INTEGRATION]
CHUNK = 100
WELL_FORMED = ("(if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then "
               "e.rule.recOk\n      else e.rule.wellFormed) = true")
IMPORT = re.compile(r"^(?:public )?import (\S+)\s*$")


class Refused(Exception):
    pass


def git(*args: str, check: bool = True) -> str:
    r = subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True)
    if check and r.returncode != 0:
        raise Refused(f"git {' '.join(args)}: {r.stderr.strip()}")
    return r.stdout


def show(ref: str, path: str) -> str:
    return git("show", f"{ref}:{path}")


def imports(text: str) -> list[str]:
    return [m.group(1) for line in text.splitlines() if (m := IMPORT.match(line))]


def added_and_removed(old: str, new: str) -> tuple[list[str], list[str]]:
    added, removed = [], []
    for line in difflib.ndiff(old.splitlines(), new.splitlines()):
        if line.startswith("+ "):
            added.append(line[2:])
        elif line.startswith("- "):
            removed.append(line[2:])
    return added, removed


def context(text: str, before: str) -> str:
    """The `namespace` line and the top-level `open` commands before the line `before`."""
    head = text[:text.index(before)]
    ns = re.findall(r"^namespace \S+$", head, re.M)
    if len(ns) != 1:
        raise Refused(f"expected one namespace before {before!r}")
    return "\n".join([ns[0], ""] + re.findall(r"^open .*$", head, re.M))


# --- OSR.lean and justfile: only added lines of the generated kinds -------------------------

def check_lists(base: str, ref: str) -> None:
    for path, ok in (("OSR.lean", lambda l: IMPORT.match(l) or not l.strip()),
                     ("justfile", lambda l: re.match(r"^\tlake env leanchecker \S+\s*$", l)
                      or not l.strip())):
        added, removed = added_and_removed(show(base, path), show(ref, path))
        if path == "justfile":
            # the parallel replay list: one printf line naming modules, which may only grow
            pa = [l for l in added if l.startswith("\tprintf ")]
            pr = [l for l in removed if l.startswith("\tprintf ")]
            if len(pa) == len(pr) == 1 and set(pr[0].split()) <= set(pa[0].split()):
                added, removed = [l for l in added if l not in pa], [l for l in removed if l not in pr]
        bad = [l for l in added if not ok(l)] + [f"(removed) {l}" for l in removed if l.strip()]
        if bad:
            raise Refused(f"{path}: changes other than generated lines:\n  " + "\n  ".join(bad[:5]))


# --- the fractional-power catalogue ----------------------------------------------------------

LISTS = re.compile(r"(?:/-- Records [^\n]*-/\n)?def catalog(?:Part\d+)? : List Entry := \[\n(.*?)\]\n", re.S)


def parse_catalog(text: str) -> tuple[str, list[str]]:
    """The text before the first record list, without import lines, and the records."""
    lists = list(LISTS.finditer(text))
    if not lists:
        raise Refused(f"{CATALOG}: no record list")
    entries = []
    for m in lists:
        entries += [e.rstrip().rstrip(",") for e in re.split(r"\n(?=  \{ rule := )", m.group(1).rstrip())
                    if e.strip()]
    pre = "\n".join(l for l in text[:lists[0].start()].splitlines() if not IMPORT.match(l))
    # Before the records layout the record type was declared in this file; compare without it.
    pre = re.sub(r"/-- A verification record of the extension.*?ds\.eraseDups\.length == ds\.length\n",
                 "", pre, flags=re.S)
    return pre.strip(), entries


def key(entry: str) -> str:
    m = re.match(r"\s*\{ rule := ([^,]+),", entry)
    if not m:
        raise Refused(f"{CATALOG}: cannot read the rule of record {entry[:80]!r}")
    return m.group(1).strip()


def norm(s: str) -> str:
    return " ".join(s.split())


def head_records() -> dict[str, str]:
    """Records on the current branch: the core catalogue and the records modules, by rule."""
    found = {}
    texts = [(ROOT / CATALOG).read_text()] + [p.read_text() for p in (ROOT / "OSR/Records").rglob("*.lean")]
    for text in texts:
        for m in re.finditer(r"\n(  \{ rule := .*?)(?=,\n  \{ rule := |\]\n)", text, re.S):
            found[key(m.group(1))] = m.group(1)
    return found


# --- the v1 catalogue -------------------------------------------------------------------------

CATALOG_DEF = re.compile(r"def catalog : List CEntry :=\n(.*?)\n\n", re.S)
WF_THEOREM = re.compile(r"theorem catalog_wellFormed : .*?\n\n", re.S)


def catalog_terms(text: str) -> list[str]:
    m = CATALOG_DEF.search(text)
    if not m:
        raise Refused(f"{INTEGRATION}: no `def catalog`")
    return [t.strip() for t in m.group(1).split("++") if t.strip()]


def integration_rest(text: str) -> str:
    """The file without import lines, the catalogue definition and its well-formedness proof."""
    text = WF_THEOREM.sub("", CATALOG_DEF.sub("", text, count=1), count=1)
    return "\n".join(l for l in text.splitlines() if not IMPORT.match(l))


# --- the records module -----------------------------------------------------------------------

def records_module(name: str, title: str, mods: list[str], fractional: list[str],
                   frac_ctx: str, terms: list[str], int_ctx: str) -> str:
    out = ["module", "", "public import OSR.FractionalPower.Catalog"]
    out += [f"public import {m}" for m in mods]
    out += ["", "@[expose] public section", "", "/-!", f"# Records of {title}", "",
            "Converted by `scripts/convert_old_pr.py` from a pull request written for the earlier",
            "layout: the records it added to `OSR/FractionalPower/Catalog.lean` and the entries it",
            "appended to the v1 catalogue in `OSR/Integration.lean`, in their order there.  Each list",
            "is elaborated in the namespace and with the `open` commands of its old file, so its",
            "names resolve as they did there.", "-/", ""]
    frac_parts, int_name = [], None
    if fractional:
        out += [frac_ctx, ""]
        ns = frac_ctx.split()[1]
        for k in range(0, len(fractional), CHUNK):
            part = fractional[k:k + CHUNK]
            n = k // CHUNK + 1
            out += [f"/-- Records {k + 1}-{k + len(part)} of `OSR.Records.{name}.fractionalRecords`. -/",
                    f"def Records.{name}.fractionalPart{n} : List Entry := [", ",\n".join(part) + "]", ""]
            frac_parts.append(f"{ns}.Records.{name}.fractionalPart{n}")
        out += [f"end {ns}", ""]
    if terms:
        out += [int_ctx, ""]
        ns = int_ctx.split()[1]
        int_name = f"{ns}.Records.{name}.entries"
        out += [f"def Records.{name}.entries : List CEntry :=", "  " + " ++\n    ".join(terms), "",
                f"theorem Records.{name}.entries_wellFormed : ∀ e ∈ Records.{name}.entries,",
                f"    {WELL_FORMED} := by", "  intro e he"]
        for t in reversed(terms[1:]):
            out += ["  rcases List.mem_append.mp he with he | h",
                    f"  case inr => exact {t}_wellFormed e h"]
        out += [f"  exact {terms[0]}_wellFormed e he", "", f"end {ns}", ""]
    out += [f"namespace OSR.Records.{name}", ""]
    if frac_parts:
        out += ["def fractionalRecords : List OSR.FractionalPower.Entry :=",
                "  " + " ++\n  ".join(frac_parts), ""]
    if int_name:
        out += ["def integrationEntries : List OSR.Calculus.CEntry :=", f"  {int_name}", "",
                "theorem integrationEntries_wellFormed : ∀ e ∈ integrationEntries,",
                f"    {WELL_FORMED} :=", f"  {int_name}_wellFormed", ""]
    out += [f"end OSR.Records.{name}", ""]
    return "\n".join(out)


def convert(ref: str, name: str, pr: str | None, commit: bool) -> str:
    if git("status", "--porcelain", "--untracked-files=no").strip():
        raise Refused("the working tree has uncommitted changes")
    if not re.fullmatch(r"[A-Z][A-Za-z0-9_]*", name):
        raise Refused(f"--name {name!r}: use a capitalised Lean identifier, e.g. Section7FullExponents")
    target = ROOT / "OSR" / "Records" / f"{name}.lean"
    if target.exists():
        raise Refused(f"{target.relative_to(ROOT)} exists already")
    base = git("merge-base", ref, "HEAD").strip()

    check_lists(base, ref)

    # Fractional-power catalogue: new records, changed records of the merge base.
    old_text, new_text = show(base, CATALOG), show(ref, CATALOG)
    old_pre, old_entries = parse_catalog(old_text)
    new_pre, new_entries = parse_catalog(new_text)
    if norm(old_pre) != norm(new_pre):
        raise Refused(f"{CATALOG}: changes outside the import lines and the record lists")
    old_by_key = {key(e): e for e in old_entries}
    new_keys = {key(e) for e in new_entries}
    if missing := [k for k in old_by_key if k not in new_keys]:
        raise Refused(f"{CATALOG}: the pull request removes records: {missing[:5]}")
    have = head_records()
    added, changed = [], []
    for e in new_entries:
        k = key(e)
        if k in old_by_key:
            if norm(e) != norm(old_by_key[k]):
                changed.append((old_by_key[k], e))
        elif k in have:
            if norm(have[k]) != norm(e):
                raise Refused(f"{CATALOG}: record {k} is on this branch in another form")
        else:
            added.append(e)
    frac_imports = [m for m in imports(new_text) if m not in imports(old_text)]

    # v1 catalogue: appended `entries` lists only.
    old_int, new_int = show(base, INTEGRATION), show(ref, INTEGRATION)
    if integration_rest(old_int) != integration_rest(new_int):
        raise Refused(f"{INTEGRATION}: changes outside the imports, `catalog` and `catalog_wellFormed`")
    old_terms, new_terms = catalog_terms(old_int), catalog_terms(new_int)
    if dropped := [t for t in old_terms if t not in new_terms]:
        raise Refused(f"{INTEGRATION}: the pull request removes {dropped} from `catalog`")
    head_text = (ROOT / INTEGRATION).read_text() + "".join(
        p.read_text() for p in (ROOT / "OSR/Records").rglob("*.lean"))
    terms = [t for t in new_terms if t not in old_terms
             and not re.search(rf"(?<![\w.]){re.escape(t)}(?![\w])", head_text)]
    if bad := [t for t in terms if not re.fullmatch(r"[\w.]+\.entries", t)]:
        raise Refused(f"{INTEGRATION}: appended terms that are not `entries` lists: {bad}")
    int_imports = [m for m in imports(new_int) if m not in imports(old_int)]

    # Merge, keep this branch's shared files, then write the conversion.
    r = subprocess.run(["git", "merge", "--no-ff", "--no-commit", ref], cwd=ROOT, capture_output=True, text=True)
    unmerged = set(git("diff", "--name-only", "--diff-filter=U").split()) - set(SHARED)
    if unmerged or (r.returncode != 0 and "CONFLICT" not in r.stdout):
        git("merge", "--abort", check=False)
        raise Refused(f"merge conflicts outside the shared files: {sorted(unmerged) or r.stderr.strip()}")
    git("checkout", "HEAD", "--", *SHARED)
    if changed:
        text = (ROOT / CATALOG).read_text()
        for old, new in changed:
            if text.count(old) != 1:
                git("merge", "--abort", check=False)
                raise Refused(f"{CATALOG}: record {key(old)} is not on this branch as the pull request saw it")
            text = text.replace(old, new)
        (ROOT / CATALOG).write_text(text)
    mods = list(dict.fromkeys(m for m in frac_imports + int_imports
                              if (ROOT / (m.replace(".", "/") + ".lean")).exists()))
    title = f"pull request #{pr}" if pr else ref
    if added or terms:
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(records_module(
            name, title, mods, added, context(new_text, "def catalogPart1 "),
            terms, context(new_int, "def catalog : List CEntry")))
    git("add", "-A", "--", *SHARED, "OSR/Records")
    summary = (f"{len(added)} new records, {len(changed)} changed records, "
               f"{len(terms)} v1 entries lists ({', '.join(terms) or 'none'})")
    if commit:
        msg = (f"Merge {title} (converted to the records layout)\n\n"
               f"scripts/convert_old_pr.py: {summary}.\n")
        git("commit", "-q", "-m", msg)
    return summary


def branch_name(pr: str) -> str:
    r = subprocess.run(["gh", "pr", "view", pr, "--json", "headRefName", "-q", ".headRefName"],
                       cwd=ROOT, capture_output=True, text=True)
    if r.returncode != 0 or not r.stdout.strip():
        raise Refused(f"gh pr view {pr}: {r.stderr.strip()}")
    name = ""
    for w in (w for w in re.split(r"[^A-Za-z0-9]+", r.stdout.strip()) if w):
        # keep numbers apart: section-7.3.4 -> Section7_3_4, chapters-2-7 -> Chapters2_7
        name += ("_" if name[-1:].isdigit() and w[0].isdigit() else "") + w[:1].upper() + w[1:]
    return name if name[:1].isalpha() else "Pr" + name


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("ref")
    ap.add_argument("--name", help="records module name, e.g. Section7FullExponents")
    ap.add_argument("--pr", help="pull request number, for the docstring and commit message")
    ap.add_argument("--no-commit", action="store_true")
    a = ap.parse_args(argv)
    try:
        name = a.name or (branch_name(a.pr) if a.pr else None)
        if not name:
            raise Refused("give --name, or --pr to name the module after the pull request's branch")
        print(f"OSR/Records/{name}.lean: " + convert(a.ref, name, a.pr, not a.no_commit))
    except Refused as e:
        print(f"convert_old_pr: {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
