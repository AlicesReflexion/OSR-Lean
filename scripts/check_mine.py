#!/usr/bin/env python3
"""Check the modules that a change adds or edits, and nothing else (`just check-mine`).

    python3 scripts/check_mine.py [BASE] [--accept-recheck REASON] [--accept-link REASON] [--plan]

A new proof takes about a second to check.  What takes long is to check old proofs again: Lake
rebuilds every module that imports a changed one.  This check therefore

1. counts the theorems of BASE that the change makes Lake check again, those in the edited files
   and those in every module that depends on them, and stops if there are more than LIMIT.  The
   usual remedy is to put new statements in a new `Stated<k>` file and new proofs in a new
   `Proofs<k>` file, and to import nothing unused in a shared `Lemmas` file.  If old theorems
   have to be checked again, say why with --accept-recheck;
2. stops if a module newly imports a `Stated`, `Proofs`, or `RuleLemmas` module of another section:
   from then on, every change to that section checks this one again, with all that depends on it.
   What two sections need goes in a small file of `OSR/Toolkit` that imports no `Stated` module.
   If the link is right (a list rule that reuses the proof of its twin, say, in a module that
   nothing else imports), say why with --accept-link;
3. scans the added lines for `sorry`, `axiom`, `native_decide` and the like;
4. builds the added and edited modules (with `one-lean` if it is on PATH), not their dependents;
5. runs `scripts/state_rubi_rules.py --check` if rule data or statements changed.  It needs the
   files that `just export` writes to `generated/`; without them the landing runs it.

`just verify-changed` builds the dependents too and audits the export.  It runs once, when
changes are merged, for all of them together.  --plan stops after step 2.  BASE is `sharom/main`
by default, as for `verify-changed`.
"""
from __future__ import annotations

import argparse
import re
import shutil
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_changed import (FORBIDDEN, ROOT, added_lines, changed_files, git, resolve_base, run, step,
                            strip_comments)

LIMIT = 500
IMPORT = re.compile(r"^(?:public )?(?:meta )?import (?:all )?(OSR\S*)", re.M)
RULE_MODULE = re.compile(r"OSR\.Rubi\.C\d+\.S\w+\.(?:Stated|Proofs|RuleLemmas)\w*")
# Records about rules, which nothing else imports: checks at sample points, rules without an instance.
RECORDS = re.compile(r"OSR\.Toolkit\.(?:Witnesses\.\w+|Retired\w+)|OSR\.Rubi\.C\d+\.NoInstance|OSRTest\..*|OSR\.Generated\..*")
THEOREM = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|public)\s+)*(?:theorem|lemma)\s", re.M)


def module(path: str) -> str:
    return path.removesuffix(".lean").replace("/", ".")


def is_source(path: str) -> bool:
    return (path.endswith(".lean") and path.startswith(("OSR/", "OSRTest/"))
            and not path.startswith(("OSR/Generated/", "OSRTest/Generated/")))


def dependents(imports: dict[str, list[str]], start: str) -> set[str]:
    """The modules that import `start`, directly or through others."""
    users = defaultdict(set)
    for m, used in imports.items():
        for x in used:
            users[x].add(m)
    seen, todo = set(), [start]
    while todo:
        for m in users[todo.pop()] - seen:
            seen.add(m)
            todo.append(m)
    return seen


def section(m: str) -> str:
    return m.rpartition(".")[0]


def section_links(imports: dict[str, list[str]]) -> set[tuple[str, str]]:
    """The imports (module, used module) of a `Stated`, `Proofs`, or `RuleLemmas` module by a
    module that is not in its section and not a record about rules."""
    return {(m, x) for m, used in imports.items() if not RECORDS.fullmatch(m) for x in used
            if RULE_MODULE.fullmatch(x) and section(x) != section(m)}


def rechecked(imports: dict[str, list[str]], old_theorems: dict[str, int], edited: list[str]
              ) -> tuple[int, list[tuple[int, str]]]:
    """How many old theorems are checked again if the `edited` modules change: in all, and for
    each edited module alone (a theorem can be counted under several of them)."""
    everything, single = set(), []
    for m in edited:
        reach = {m} | dependents(imports, m)
        everything |= reach
        single.append((sum(old_theorems.get(x, 0) for x in reach), m))
    return sum(old_theorems.get(x, 0) for x in everything), sorted(single, reverse=True)


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("base", nargs="?")
    ap.add_argument("--accept-recheck", metavar="REASON", help="why old theorems have to be checked again")
    ap.add_argument("--accept-link", metavar="REASON", help="why a module needs the rules of another section")
    ap.add_argument("--plan", action="store_true", help="only count what would be checked again")
    a = ap.parse_args(argv)
    base = resolve_base(a.base or "sharom/main", explicit=a.base is not None)
    merge_base = git("merge-base", base, "HEAD").strip()
    files = changed_files(base)
    lean = [f for f in files if is_source(f) and (ROOT / f).exists()]
    before = set(git("ls-tree", "-r", "--name-only", merge_base, "OSR", "OSRTest").split())
    edited = [f for f in lean if f in before]

    sources = [str(p.relative_to(ROOT)) for top in ("OSR", "OSRTest") for p in (ROOT / top).rglob("*.lean")]
    imports, old_imports, old_theorems = {}, {}, {}
    for f in filter(is_source, sources):
        text = (ROOT / f).read_text(encoding="utf-8")
        imports[module(f)] = IMPORT.findall(text)
        if f in before:
            old = git("show", f"{merge_base}:{f}") if f in edited else text
            old_theorems[module(f)] = len(THEOREM.findall(old))
            old_imports[module(f)] = IMPORT.findall(old)
    total, single = rechecked(imports, old_theorems, [module(f) for f in edited])
    print(f"check-mine: {len(lean) - len(edited)} new and {len(edited)} edited modules since {base}; "
          f"{total} old theorems would be checked again")
    for n, m in single[:8]:
        if n:
            print(f"  {n:5}  because of {m}")
    if total > LIMIT:
        if not a.accept_recheck:
            print(f"FAILED: more than {LIMIT}. Put new statements and proofs in new Stated and Proofs files, or "
                  "give the reason with --accept-recheck.")
            return 1
        print(f"accepted: {a.accept_recheck}")
    links = sorted(section_links(imports) - section_links(old_imports))
    if links:
        print("new imports of the rules of another section:")
        for m, x in links:
            print(f"  {m} imports {x}")
        if not a.accept_link:
            print("FAILED: put what both sections need in a file of OSR/Toolkit that imports no Stated module "
                  "(docs/core-v2.md, section 8), or give the reason with --accept-link.")
            return 1
        print(f"accepted: {a.accept_link}")
    if a.plan:
        return 0

    step("forbidden tokens in added lines")
    bad = [f"{f}:{n}: {t.strip()}" for f in lean
           for n, t in strip_comments(added_lines(base, f)) if FORBIDDEN.search(t)]
    if bad:
        print("\n".join(bad))
        print("FAILED: forbidden tokens")
        return 1

    step(f"build {len(lean)} modules")
    if run([sys.executable, "scripts/aggregate.py"]).returncode != 0:
        print("FAILED: scripts/aggregate.py")
        return 1
    launcher = [found] if (found := shutil.which("one-lean")) else []
    if lean and run([*launcher, "lake", "build", "--log-level=error", *map(module, lean)]).returncode != 0:
        print("FAILED: build")
        return 1

    if any(f.startswith(("data/", "scripts/")) or "/Stated" in f for f in files):
        step("statements agree with the rule data")
        if not all((ROOT / "generated" / f"integration.{kind}.json").exists() for kind in ("osr", "report")):
            print("skipped: there is no export in generated/, which this check reads. The landing runs it "
                  "(or: just export, then just check-mine).")
        elif run([sys.executable, "scripts/state_rubi_rules.py", "--check"]).returncode != 0:
            print("FAILED: scripts/state_rubi_rules.py --check")
            return 1
    step("passed (dependents and the export audit: just verify-changed, when changes are merged)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
