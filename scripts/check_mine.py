#!/usr/bin/env python3
"""Check the modules that a change adds or edits, and nothing else (`just check-mine`).

    python3 scripts/check_mine.py [BASE] [--accept-recheck REASON] [--accept-link REASON]
                                  [--accept-unproved REASON] [--accept-lost-parameters REASON] [--plan]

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
   It also stops if a rule moved to another module and some module names it without importing the
   new one, directly or through others.
   If the link is right (a list rule that reuses the proof of its twin, say, in a module that
   nothing else imports), say why with --accept-link;
3. scans the added lines for `sorry`, `axiom`, `native_decide` and the like;
4. checks where the proofs of a rule are: the export finds a theorem of a rule only in the module that
   its row in data/layout-v2.tsv names, or in a module of the same section that this one imports,
   directly or not.  It stops if a rule whose row changed, or that a changed file proves, has a
   theorem elsewhere.  It also stops if a rule that BASE proves (or refutes) still has its row, but no
   theorem in that domain is left.  If that is right, say why with --accept-unproved.  And it stops if
   a file of OSR, OSRExport, or OSRTest still names a theorem or a rule that the change removes or renames, or
   if two files of OSR declare the same full name, one of them in this change.  And it stops if a
   changed condition excludes parameters that the old one allowed, unless the integrand or the result
   divides by zero there (scripts/parameters_kept.py, which tries small parameters).  If the old
   statement was wrong there, say why with --accept-lost-parameters;
5. builds the added and edited modules (with `one-lean` if it is on PATH), not their dependents,
   except the proofs that a rule has no instance (`OSR/Rubi/C<chapter>/NoInstance.lean`): if the
   statement of such a rule changes, that file is built too, for the proof may no longer hold.  The
   modules with the proofs of the variants (`<rule>_*`) of a rule whose statement changes are built
   too, for a variant `{rule with ...}` changes with it.  Other modules that name such a rule are built
   too if they are at most 10; otherwise they are only listed, for the hand-in;
6. checks the rules whose row changed, or that a changed file proves, as the export does
   (`OSRExport.Discovery.discoverRow`): the type of each theorem, its axioms, that the head list
   `<decl>.heads` is the one of the statement, and that a rule with open heads is not stated with
   `Holds` or `HoldsF`;
7. runs `scripts/state_rubi_rules.py --check` if rule data or statements changed.  It needs the
   files that `just export` writes to `generated/`; without them the landing runs it.

`just verify-changed` builds the dependents too and audits the export.  It runs once, when
changes are merged, for all of them together.  --plan stops after step 2.  BASE is `sharom/main`
by default, as for `verify-changed`.
"""
from __future__ import annotations

import argparse
import bisect
import functools
import re
import shutil
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import parameters_kept
from verify_changed import (FORBIDDEN, ROOT, added_lines, changed_files, git, resolve_base, run, step,
                            strip_comments)

LIMIT = 500
FEW = 10  # modules that name a changed rule: up to this number they are built
IMPORT = re.compile(r"^(?:public )?(?:meta )?import (?:all )?(OSR\S*)", re.M)
RULE_MODULE = re.compile(r"OSR\.Rubi\.C\d+\.S\w+\.(?:Stated|Proofs|RuleLemmas)\w*")
# Records about rules, which nothing else imports: checks at sample points, rules without an instance.
RECORDS = re.compile(r"OSR\.Toolkit\.(?:Witnesses\.\w+|Retired\w+)|OSR\.Rubi\.C\d+\.NoInstance|OSRTest\..*|OSR\.Generated\..*")
THEOREM_NAME = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:protected|public)\s+)*(?:theorem|lemma)\s+([^\s:({\[]+)", re.M)
NO_INSTANCE = re.compile(r"^theorem (?:(\S+)\.)?(\w+)_no_(?:real|complex)_instance\b", re.M)
WORD = re.compile(r"[\w'?!]+")
NAMESPACE = re.compile(r"^namespace (\S+)", re.M)
OPEN = re.compile(r"^open (?!scoped)([^\n(]+)", re.M)
DECLARATION = re.compile(
    r"^(?:(namespace) (\S+)|(?:@\[expose\] )?(?:(?:public|noncomputable) )*(section|mutual)\b|(end)\b[ \t]*(\S*)"
    r"|(?:@\[[^\]]*\]\s*)?((?:(?:private|protected|public|noncomputable|scoped|local|meta|partial|unsafe|nonrec)\s+)*)"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|opaque|axiom|instance)\s+([^\s:({\[]+))", re.M)
RULE = re.compile(r"^(?:noncomputable )?def (\w+) : CRule\b", re.M)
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


@functools.lru_cache(maxsize=4)
def namespaces(text: str) -> list[tuple[int, str]]:
    """Where each `namespace` line starts, and its name."""
    return [(m.start(), m[1]) for m in NAMESPACE.finditer(text)]


def last_namespace(text: str, at: int) -> str:
    spaces = namespaces(text)
    n = bisect.bisect_left(spaces, (at, ""))
    return spaces[n - 1][1] if n else ""


def theorems(text: str) -> set[str]:
    """The full names of the theorems of a module, as data/layout-v2.tsv writes them."""
    out = set()
    for m in THEOREM_NAME.finditer(text):
        space, name = last_namespace(text, m.start()), m[1].removeprefix("_root_.")
        out.add(name if name.startswith("OSR.") or not space else f"{space}.{name}")
    return out


def declared(text: str) -> set[str]:
    """The full names of the theorems and rules of a module."""
    return theorems(text) | rules(text).keys()


def declarations(text: str) -> dict[str, int]:
    """The full names of what a file declares, private names left out, and their lines.  This follows
    `namespace`, `section`, and `end`."""
    out, opened = {}, []  # opened: the name of each open namespace, "" for a section
    for m in DECLARATION.finditer(text):
        if m[1]:
            opened.append(m[2])
        elif m[3]:
            opened.append("")
        elif m[4]:
            if m[5] in opened:  # it also closes the sections without an `end` of their own
                while opened.pop() != m[5]:
                    pass
            elif opened and not opened[-1]:
                opened.pop()
        elif "private" not in m[6].split() and m[7] != ":=":
            name = m[7]
            full = name[7:] if name.startswith("_root_.") else ".".join([*filter(None, opened), name])
            out.setdefault(full, text.count("\n", 0, m.start()) + 1)
    return out


def declared_twice(texts: dict[str, str], files: set[str]) -> list[tuple[str, str, int, str, int]]:
    """The names (name, file, line, other file, line) that a file of `files` declares and another file of
    `texts` (path -> text) too: Lean refuses to import both."""
    where, out = defaultdict(list), []
    for path, text in texts.items():
        for name, line in declarations(text).items():
            where[name].append((path, line))
    for name, places in where.items():
        if len(places) > 1 and (mine := next((p for p in places if p[0] in files), None)):
            out += [(name, *mine, *other) for other in places if other != mine]
    return sorted(out)


def within_section(imports: dict[str, list[str]], start: str) -> set[str]:
    """`start` and the modules of its section that it imports, directly or through others."""
    seen, todo = {start}, [start]
    while todo:
        for m in imports.get(todo.pop(), []):
            if section(m) == section(start) and m not in seen:
                seen.add(m)
                todo.append(m)
    return seen


def out_of_reach(rows: list[str], old_rows: set[str], proved: dict[str, set[str]],
                 imports: dict[str, list[str]], changed: set[str]) -> list[tuple[str, str, str]]:
    """The theorems (theorem, its module, the module of the row) that the export does not find, for the
    layout rows that are not in `old_rows` and for the theorems of the `changed` modules.  `proved` has
    the theorems of each module."""
    at = defaultdict(set)
    for m, names in proved.items():
        for t in names:
            at[t].add(m)
    out = []
    for row in rows:
        fields = row.split("\t")
        if row.startswith(("#", "id\t")) or len(fields) < 6:
            continue
        found = [(t, m) for t in fields[5].split() for m in sorted(at.get(t, ()))
                 if row not in old_rows or m in changed]
        if found:
            reach = within_section(imports, fields[3])
            out += [(t, m, fields[3]) for t, m in found if m not in reach]
    return out


def no_longer_proved(rows: list[str], old_rows: set[str], now: set[str], before: set[str]) -> list[tuple[str, str]]:
    """The rules (rule, "ℝ" or "ℂ") that still have a layout row, but whose theorems in that domain
    are all gone: `before` had one, `now` has none.  Rules that never had a proof are not listed."""
    def theorems_of(lines) -> dict[str, list[str]]:
        return {c[0]: c[5].split() for c in (r.split("\t") for r in lines) if len(c) > 5}

    old, out = theorems_of(old_rows), []
    for rule, names in theorems_of(rows).items():
        for domain, suffix in (("ℝ", "_real"), ("ℂ", "_complex")):
            if (any(t in before for t in old.get(rule, ()) if t.endswith(suffix))
                    and not any(t in now for t in names if t.endswith(suffix))):
                out.append((rule, domain))
    return out


def still_named(removed: set[str], texts: dict[str, str]) -> list[tuple[str, int, str]]:
    """The places (file, line, name) in `texts` (path -> text) that name a theorem or rule of `removed` (full
    names): with its namespace, or without it in a file that opens or continues that namespace.  A name without
    its namespace is another one if the namespace at that place declares it."""
    by_name, out = defaultdict(list), []
    for full in removed:
        by_name[full.rpartition(".")[2]].append(full)
    for path, text in texts.items():
        found = by_name.keys() & set(WORD.findall(text))
        if not found:
            continue
        own = declared(text)
        spaces = set(NAMESPACE.findall(text)) | {s for l in OPEN.findall(text) for s in l.split()}
        for name in found:
            for m in re.finditer(rf"(?<![\w'?!]){re.escape(name)}(?![\w'?!])", text):
                before = re.search(r"[\w.'?!]*$", text[max(0, m.start() - 200):m.start()])[0].rstrip(".")
                if not before and f"{last_namespace(text, m.start())}.{name}" in own:
                    continue
                for full in by_name[name]:
                    space = full.rpartition(".")[0]
                    if before.rpartition(".")[2] == space.rpartition(".")[2] or not before and any(
                            space == s or space.endswith("." + s) for s in spaces):
                        out.append((path, text.count("\n", 0, m.start()) + 1, full))
    return sorted(out)


def not_examined(ranges: list[str], rows: list[str], proved: set[str]) -> list[tuple[str, str, str]]:
    """The rules (rule, "ℝ" or "ℂ", condition) with a proof for all exponents in a domain where an
    `added` row of data/condition-ranges.tsv says "not examined".  The status page needs an outcome
    there (`status_inventory.check_examined`)."""
    theorems_of = {c[0]: c[5].split() for c in (r.split("\t") for r in rows) if len(c) > 5}
    out = []
    for row in ranges:
        c = row.split("\t")
        if row.startswith("#") or len(c) < 5 or c[1] != "added":
            continue
        for domain, suffix, said in (("ℝ", "fractional_real", c[3]), ("ℂ", "fractional_complex", c[4])):
            if said == "not examined" and any(t in proved and t.endswith(suffix)
                                              for t in theorems_of.get(c[0], ())):
                out.append((c[0], domain, c[2]))
    return out


def variant_modules(rows: list[str], changed: set[str], proved: dict[str, set[str]]) -> set[str]:
    """The modules with the proofs of the variants (ids `<base>_*`) of the `changed` rules (full names).
    A variant written as `{base with ...}` takes over what changes in its base, cuts for instance."""
    fields = [c for c in (r.split("\t") for r in rows if not r.startswith(("#", "id\t"))) if len(c) > 5]
    bases = {c[0] for c in fields if c[4] in changed}
    out = set()
    for rule, _, _, proofs, _, names, *_ in fields:
        parts = rule.split("_")
        if (any("_".join(parts[:k]) in bases for k in range(1, len(parts)))
                and proved.get(proofs, set()) & set(names.split())):
            out.add(proofs)
    return out


def naming_modules(changed: set[str], texts: dict[str, str], imports: dict[str, list[str]]) -> set[str]:
    """The modules (of `texts`, module -> text) that name one of the `changed` rules (full names) and import
    it, directly or through others, and are not Stated files: an old theorem there can be about the rule
    without being in its layout row."""
    stated = {m for m, text in texts.items() if ".Stated" in m and rules(text).keys() & changed}
    near = set().union(*(dependents(imports, m) for m in stated))
    return {m for m, _, _ in still_named(changed, {m: texts[m] for m in near if m in texts and ".Stated" not in m})}


def rows_to_check(rows: list[str], old_rows: set[str], proved: dict[str, set[str]], built: set[str]
                  ) -> list[tuple[str, str, str]]:
    """The layout rows (id, stated module, proofs module) that the export will read anew and whose proofs
    module is `built`: those not in `old_rows`, and those with a theorem of a built module."""
    names = {t for m in built for t in proved.get(m, ())}
    out = []
    for row in rows:
        fields = row.split("\t")
        if row.startswith(("#", "id\t")) or len(fields) < 6 or fields[3] not in built:
            continue
        if row not in old_rows or names & set(fields[5].split()):
            out.append((fields[0], fields[2], fields[3]))
    return out


# Runs the export's checks on some rows; {imports} and {ids} are filled in.
ROW_CHECK = """import OSRExport.Discovery
{imports}
open Lean OSRExport.Discovery OSR.Calculus

/-- Why the export refuses the form of a rule (`checkIntRule` in scripts/Export.lean), with the variables that
are the problem. RUBI's integrand has to give every variable of the result a value. -/
def formProblems (r : CRule) : List String :=
  let residual := r.shape == .antiderivRec || r.shape == .antiderivSubst || r.shape == .antiderivShared
  let free (what : String) (e : OSR.Expr) (known : List String) (why : String) :=
    match (e.varList.filter fun n => n != r.x && !known.contains n).eraseDups with
    | [] => []
    | ns => [s!"{what} has {", ".intercalate ns}, {why}"]
  let undeclared := "which `independent` does not list"
  let found := free "the integrand" r.body r.independent undeclared ++
    free "the result" r.result (r.body.varList ++ if residual then r.holes else [])
      "which the integrand does not have, so matching it gives them no value" ++
    (if residual then
      (r.integrals.map fun (h, H) => free s!"the remaining integral {h}" H
        (r.independent ++ if r.shape == .antiderivShared then r.holes else []) undeclared).flatten ++
      (r.substs.map fun (h, g) => free s!"the substitution of {h}" g r.independent undeclared).flatten
    else [])
  let checks := [(residual || r.wellFormed, "ill-formed calculus rule"), (r.recOk, "ill-formed residual integrals"),
    (r.excludedOk, "ill-formed excluded points"), (r.offCutOk, "ill-formed branch cuts"),
    (r.conditionsOk, "conditions that name the variable of integration or a variable that `independent` does not list")]
  let failed := (checks.filter (!·.1)).map (·.2)
  if failed.isEmpty then [] else failed ++ found

unsafe def checkRows : MetaM Unit := do
  let ids := [{ids}]
  let marked (path : System.FilePath) := do
    IO.ofExcept <| (parseNoInstance (← IO.FS.readFile path)).mapError IO.userError
  let rows ← readLayout "data/layout-v2.tsv"
  let rows ← IO.ofExcept <| ((attachNoInstance rows (← marked "data/no-instance.tsv")).bind
    (attachNoCommonDomain · (← marked "data/no-common-domain.tsv"))).mapError IO.userError
  for row in rows do
    if ids.contains row.id then
      try
        let problems := formProblems (← discoverRow row).rule
        unless problems.isEmpty do throwError "{row.id}: {"; ".intercalate problems}"
      catch e => logError e.toMessageData

#eval checkRows
"""


def row_check(rows: list[tuple[str, str, str]]) -> str:
    """The Lean file that checks `rows` as the export does."""
    modules = sorted({m for _, *used in rows for m in used})
    return (ROW_CHECK.replace("{imports}", "\n".join(f"import {m}" for m in modules))
            .replace("{ids}", ", ".join(f'"{i}"' for i, *_ in rows)))


def rules(text: str) -> dict[str, str]:
    """The rules that a `Stated` module defines: full name -> the text of the definition."""
    return {f"{last_namespace(text, m.start())}.{m[1]}": re.split(r"\n\s*\n", text[m.start():], maxsplit=1)[0]
            for m in RULE.finditer(text)}


def changed_rules(old: str, new: str) -> set[str]:
    """The rules of the old text that the new one states differently, or not at all."""
    after = rules(new)
    return {name for name, body in rules(old).items() if after.get(name) != body}


def used_modules(imports: dict[str, list[str]], start: str) -> set[str]:
    """The modules that `start` imports, directly or through others."""
    seen, todo = set(), [start]
    while todo:
        for m in set(imports.get(todo.pop(), ())) - seen:
            seen.add(m)
            todo.append(m)
    return seen


def not_reached(imports: dict[str, list[str]], texts: dict[str, str], moved: dict[str, str]
                ) -> list[tuple[str, str, str]]:
    """The modules that name a rule of `moved` (full name -> the module that states it now) without
    importing that module, directly or through others: (module, rule, module of the rule)."""
    by_name, out = defaultdict(list), []
    for rule, new in moved.items():
        by_name[rule.rpartition(".")[2]].append((rule, new))
    for m, text in texts.items():
        spaces, reach = set(NAMESPACE.findall(text)), None
        for name in set(re.findall(r"\w+", text)) & by_name.keys():
            for rule, new in by_name[name]:
                full, last = rule.rpartition(".")[0], ".".join(rule.split(".")[-2:])
                named = full in spaces or re.search(rf"(?<!\w){re.escape(last)}(?!\w)", text)
                if named and m != new:
                    reach = used_modules(imports, m) if reach is None else reach
                    if new not in reach:
                        out.append((m, rule, new))
    return sorted(out)


def without_instance(texts: dict[str, str], changed: set[str]) -> dict[str, list[str]]:
    """The modules of `texts` that prove that one of the `changed` rules has no instance, with these rules."""
    out = {}
    for m, text in texts.items():
        names = {f"{t[1] or last_namespace(text, t.start())}.{t[2]}" for t in NO_INSTANCE.finditer(text)}
        if found := sorted(names & changed):
            out[m] = found
    return out


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("base", nargs="?")
    ap.add_argument("--accept-recheck", metavar="REASON", help="why old theorems have to be checked again")
    ap.add_argument("--accept-link", metavar="REASON", help="why a module needs the rules of another section")
    ap.add_argument("--accept-unproved", metavar="REASON", help="why a rule loses its last theorem in a domain")
    ap.add_argument("--accept-lost-parameters", metavar="REASON", help="why a condition excludes more than before")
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
    texts, old_names = {}, set()  # the text of each source; the theorems and rules of BASE in files that change
    for f in filter(is_source, sources):
        text = texts[f] = (ROOT / f).read_text(encoding="utf-8")
        imports[module(f)] = IMPORT.findall(text)
        if f in before:
            old = git("show", f"{merge_base}:{f}") if f in edited else text
            old_theorems[module(f)] = len(THEOREM.findall(old))
            old_imports[module(f)] = IMPORT.findall(old)
            if f in edited:
                old_names |= declared(old)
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
    for f in before:
        if is_source(f) and not (ROOT / f).exists():
            old_names |= declared(git("show", f"{merge_base}:{f}"))
    if old_names:  # one that moved to another file is not removed
        removed = old_names - set().union(*map(declared, texts.values()))
        others = {str(p.relative_to(ROOT)): p.read_text(encoding="utf-8") for p in (ROOT / "OSRExport").rglob("*.lean")}
        if places := still_named(removed, texts | others) if removed else []:
            for path, n, name in places:
                print(f"  {path}:{n} names {name}, which this change removes")
            print("FAILED: put these names back, or change the places that name them.")
            return 1
    if twice := declared_twice({f: t for f, t in texts.items() if f.startswith("OSR/")}, set(lean)):
        for name, f, n, other, k in twice:
            print(f"  {f}:{n} declares {name}, which {other}:{k} declares too")
        print("FAILED: Lean can't import two files that declare the same name. Rename one, or use the other one.")
        return 1
    layout = "data/layout-v2.tsv"
    proved = {m: theorems((ROOT / f"{m.replace('.', '/')}.lean").read_text(encoding="utf-8"))
              for m in imports if m.startswith("OSR.Rubi.")}
    rows = (ROOT / layout).read_text(encoding="utf-8").splitlines()
    old_rows = set(git("show", f"{merge_base}:{layout}").splitlines())
    lost = out_of_reach(rows, old_rows, proved, imports, {module(f) for f in lean})
    if lost:
        for t, m, row in lost:
            print(f"  {t} is in {m}, and {row}, which the row of the rule names, does not import that")
        print("FAILED: the export would not find these theorems. Import the module with the older proof in the one "
              f"that the row names, or change the row ({layout}).")
        return 1
    # Files that did not change have the same theorems as before.
    now, fresh = set().union(*proved.values()), {module(f) for f in lean}
    old_proved = old_names.union(*(names for m, names in proved.items() if m not in fresh))
    if missing := no_longer_proved(rows, old_rows, now, old_proved):
        for rule, domain in missing:
            print(f"  {rule} has a row in {layout}, but its theorems over {domain} are gone")
        if not a.accept_unproved:
            print("FAILED: put the theorems back, or remove the row, the definition, and the notes of a variant that "
                  "its base rule now covers. If the rule is unproved on purpose, give the reason with --accept-unproved.")
            return 1
        print(f"accepted: {a.accept_unproved}")
    open_rows = not_examined((ROOT / "data/condition-ranges.tsv").read_text(encoding="utf-8").splitlines(),
                             (ROOT / layout).read_text(encoding="utf-8").splitlines(),
                             set().union(*proved.values()))
    if open_rows:
        for rule, domain, condition in open_rows:
            print(f"  {rule} is proved over {domain}, but its added condition {condition} is \"not examined\" there")
        print("FAILED: say in data/condition-ranges.tsv what RUBI's rule does there without the condition.")
        return 1
    if not parameters_kept.report(merge_base):
        if not a.accept_lost_parameters:
            print("FAILED: the new conditions exclude these parameters, but nothing divides by zero there. Drop the "
                  "condition, or weaken it, or keep a variant that covers them. If the old statement was wrong there, "
                  "give the reason with --accept-lost-parameters.")
            return 1
        print(f"accepted: {a.accept_lost_parameters}")
    changed, gone = set(), set()
    for f in before:
        if re.fullmatch(r"OSR/Rubi/C\d+/S\w+/Stated\w*\.lean", f) and (f in edited or not (ROOT / f).exists()):
            now = (ROOT / f).read_text(encoding="utf-8") if f in edited else ""
            old = git("show", f"{merge_base}:{f}")
            changed |= changed_rules(old, now)
            gone |= rules(old).keys() - rules(now).keys()
    if gone:
        moved = {name: module(f) for f in lean if "/Stated" in f for name in rules(texts[f]) if name in gone}
        if left := not_reached(imports, {module(f): text for f, text in texts.items()}, moved):
            print("FAILED: these modules name a rule that moved, but do not import the module that states it now:")
            for m, rule, new in left:
                print(f"  {m} names {rule}, now in {new}")
            return 1
    records = without_instance({module(str(p.relative_to(ROOT))): p.read_text(encoding="utf-8")
                                for p in (ROOT / "OSR" / "Rubi").glob("C*/NoInstance.lean")}, changed)
    for m, names in sorted(records.items()):
        print(f"{m} proves that rules have no instance whose statements change; it is built too: {', '.join(names)}")
    planned = {*map(module, lean), *records, *variant_modules(rows, changed, proved)}
    naming = sorted(naming_modules(changed, {module(f): text for f, text in texts.items()}, imports) - planned)
    if naming:
        print(f"other modules that name a rule whose statement changes: {len(naming)}; " + (
            "they are built too:" if len(naming) <= FEW else
            f"that is more than {FEW}, so they are not built. Name them in the hand-in:"))
        for m in naming:
            print(f"  {m}")
    if a.plan:
        return 0

    step("forbidden tokens in added lines")
    bad = [f"{f}:{n}: {t.strip()}" for f in lean
           for n, t in strip_comments(added_lines(base, f)) if FORBIDDEN.search(t)]
    if bad:
        print("\n".join(bad))
        print("FAILED: forbidden tokens")
        return 1

    variants = variant_modules(rows, changed, proved) - {module(f) for f in lean}
    build = list(dict.fromkeys([*map(module, lean), *sorted(records), *sorted(variants),
                                *(naming if len(naming) <= FEW else ())]))
    if variants:
        print(f"{len(variants)} of the modules are built for the variants of rules whose statements change")
    step(f"build {len(build)} modules")
    if run([sys.executable, "scripts/aggregate.py"]).returncode != 0:
        print("FAILED: scripts/aggregate.py")
        return 1
    launcher = [found] if (found := shutil.which("one-lean")) else []
    if build and run([*launcher, "lake", "build", "--log-level=error", *build]).returncode != 0:
        print("FAILED: build")
        if records:
            print("If the error is in a NoInstance file: a rule with a changed statement may have instances now. Then "
                  "remove its theorem there, and its row in data/no-instance.tsv if it has one.")
        return 1

    if anew := rows_to_check(rows, old_rows, proved, set(build)):
        step(f"the export's checks of {len(anew)} rules")
        path = ROOT / ".lake" / "build" / "check_rows.lean"
        path.write_text(row_check(anew), encoding="utf-8")
        if (run([*launcher, "lake", "build", "--log-level=error", "OSRExport.Discovery"]).returncode != 0
                # not `lake env lean`: it does not see modules that Lake keeps only in its artifact cache
                or run([*launcher, "lake", "lean", str(path)]).returncode != 0):
            print("FAILED: the export would refuse these rules")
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
