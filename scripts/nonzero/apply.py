#!/usr/bin/env python3
"""Add the nonzero conditions of `plan.tsv` to the older rules.

For every rule of the plan:
* its definition gets the conditions; a definition built from it (a variant) keeps the ones it had;
* a counterexample that the conditions exclude is removed, with the lemmas that only it used;
* a theorem of another record that proves the rule becomes its proof
  (`OSR/Toolkit/WeakerConditions.lean`), at the end of the rule's proofs module;
* its notes say which conditions were added and why.

`broken.tsv` lists theorems that stop holding although the plan keeps them; they are removed too.
Names are looked up in the files as they are, so the script runs on any branch where the rules
and their theorems keep their names.  Run it once, on a tree without these conditions.

Usage: python3 scripts/nonzero/apply.py [--check]   (--check writes nothing)
"""
from __future__ import annotations

import collections
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import edit  # noqa: E402
import lean_terms  # noqa: E402
import repairs  # noqa: E402
import rule_notes  # noqa: E402
from lean_files import IDENT, Block, Library  # noqa: E402

HERE = pathlib.Path(__file__).parent
HELPER = "OSR.Toolkit.WeakerConditions"
HEAD = "\n/-! ## Rules proved by a record with the same or weaker conditions -/\n\n"
COMMENT = re.compile(r'/-.*?-/|--[^\n]*|"[^"]*"', re.S)


class Plan:
    def __init__(self):
        self.new: dict[str, list[str]] = {}      # rule declaration -> conditions to add
        self.id_of: dict[str, str] = {}
        self.decl: dict[str, str] = {}
        self.notes = collections.defaultdict(list)
        self.drop, self.keep, self.promote = [], [], []
        self.heads: dict[str, list[str]] = {}
        for line in (HERE / "plan.tsv").read_text(encoding="utf-8").splitlines():
            if line.startswith("#"):
                continue
            rule, action, arg, detail = line.split("\t")
            if action == "conditions":
                self.decl[rule], self.id_of[arg] = arg, rule
                self.new[arg] = self.new.get(arg, []) + [f'.ne (.var "{v}") (.int {k})' for v, k in
                                 (z.split("≠") for z in detail.split())]
            elif action == "degree":
                d = json.loads(detail)
                self.decl[rule], self.id_of[arg] = arg, rule
                self.new.setdefault(arg, []).extend(d["conditions"])
                self.heads[arg] = d
            elif action == "note":
                self.notes[rule].append(arg)
            elif action == "drop":
                self.drop.append((rule, arg, detail))
            elif action == "keep":
                self.keep.append((rule, arg, detail))
            elif action == "promote":
                self.promote.append((rule, arg, json.loads(detail)))
        path = HERE / "broken.tsv"
        self.broken = [] if not path.exists() else [
            z.split("\t")[0] for z in path.read_text(encoding="utf-8").splitlines()
            if z and not z.startswith("#")]


def references(b: Block, lib: Library) -> set[str]:
    out = set()
    for token in set(IDENT.findall(COMMENT.sub(" ", b.text))):
        x = token
        while True:
            if x.split(".")[-1] in lib.by_last:
                c = lib.resolve(x, b)
                if c is not None:
                    if c is not b:
                        out.add(c.name)
                    break
                named = lib.by_last[x.split(".")[-1]]
                if x == token and len(named) < 4:  # opened in a way this script does not see
                    out |= {z.name for z in named if ("." + z.name).endswith("." + x)}
            if "." not in x:
                break
            x = x.rsplit(".", 1)[0]
    return out


def dead(lib: Library, roots: set[str], changed=frozenset()) -> set[str]:
    """`roots` and the declarations that only they use.  The shared lemmas (outside the chapters)
    stay, except the ones about a rule in `changed`."""
    refs = {n: references(b, lib) for n, b in lib.by_name.items()}
    users = collections.defaultdict(set)
    for n, r in refs.items():
        for q in r:
            users[q].add(n)
    pinned = set()
    for blocks in lib.files.values():
        for b in blocks:
            if not b.name and not re.match(r"\s*(?:import|public|module|open|namespace|end|section|/-|@)", b.text):
                pinned |= references(b, lib)
    out, todo = set(roots), list(roots)
    while todo:
        for q in refs[todo.pop()]:
            b = lib.by_name[q]
            if q in out or q in pinned or lib.is_rule(b) or (
                    "Rubi" not in b.path.parts and not refs[q] & changed) or re.search(r"^@\[", b.text, re.M):
                continue
            if users[q] <= out:
                out.add(q)
                todo.append(q)
    return out


def imports_of(text: str) -> list[str]:
    return re.findall(r"^(?:public )?(?:meta )?import (?:all )?(\S+)", text, re.M)


def add_import(text: str, module: str) -> str:
    if module in imports_of(text):
        return text
    return re.sub(r"^public import ", f"public import {module}\npublic import ", text, count=1, flags=re.M)


# `… : ¬rule13.HoldsF .real := by show ¬Toolkit.r1113c13.HoldsF .real`: the rule and its copy
COPY = re.compile(r": ¬ ?([\w.]+)\.Holds\w* [^\n]*:= by\s+show ¬ ?((?:OSR\.)?Toolkit\.\w+)\.Holds")


def main() -> None:
    write = "--check" not in sys.argv
    lib, plan = Library(ROOT), Plan()
    count = collections.Counter()
    missing = [d for d in plan.new if d not in lib.by_name]
    if missing:
        sys.exit(f"rule declarations not found: {missing[:10]}")
    done = [d for d, cs in plan.new.items() if any(
        c in edit.conditions(lib.by_name[d], lib) for c in cs)]
    if done:
        sys.exit(f"these rules have some of the conditions already: {done[:10]}")
    text = {id(b): b.text for blocks in lib.files.values() for b in blocks}

    # the definitions
    old = {d: edit.conditions(lib.by_name[d], lib) for d in plan.new}
    for name, b in lib.by_name.items():
        if not lib.is_rule(b):
            continue
        frozen = edit.freeze(b, old, lib)
        if frozen is not None:
            text[id(b)] = frozen
            count["definitions built from a changed rule, which keep their conditions"] += name not in old
        if name in plan.new:
            value = old[name]
            text[id(b)] = edit.set_conditions(b, edit.append(value, plan.new[name]))
            count["rules changed"] += 1
    needs = collections.defaultdict(set)
    for d, h in plan.heads.items():
        b = lib.by_name[d + ".heads"]
        text[id(b)] = re.sub(r":= \[.*\]", lambda _: f":= [{', '.join(h['heads'])}]", b.text, flags=re.S)
        needs[lib.module(b.path)] |= set(h["imports"])
        count["rules with a new head"] += 1

    # the counterexamples
    roots = {t for _, t, _ in plan.drop} | set(plan.broken)
    absent = sorted(t for t in roots if t not in lib.by_name)
    if absent:
        print("not in the files, so not removed (or a new proof that is left out):", *absent)
    gone = dead(lib, roots - set(absent), set(plan.new))
    for n in gone:
        text[id(lib.by_name[n])] = ""
    count["counterexamples removed"] = len({t for _, t, _ in plan.drop} & gone)
    count["lemmas removed that only they used"] = len(gone) - len(roots & gone)

    # the lists of counterexamples in OSR/Toolkit/RetiredCatalogue.lean
    for n, b in lib.by_name.items():
        if n not in gone and "counterexamples := [(" in text[id(b)]:
            def entry(m: re.Match) -> str:
                c = lib.resolve(m[2], b)
                count["entries of the retired catalogue without their counterexample"] += (
                    out := c is not None and c.name in gone)
                return "" if out else m[0]
            t = re.sub(r"(\(\.(?:real|complex), ``)([\w.]+)\)(?:, (?=\())?", entry, text[id(b)])
            text[id(b)] = re.sub(r"(counterexamples := \[\([^\]]*\)), \]", r"\1]", t)

    for n in repairs.EDITS:
        b = lib.by_name[n]
        text[id(b)] = repairs.edit(n, text[id(b)])
    for n, short in repairs.BEFORE.items():
        b = lib.by_name[n]
        rule = lib.resolve(short, b)
        text[id(b)] = repairs.before(n, text[id(b)], old[rule.name])
    count["proofs repaired"] = len(repairs.EDITS) + len(repairs.BEFORE)

    # some of the others speak about a copy of the rule in OSR/Toolkit, which keeps the old conditions
    for _, t, _ in plan.keep:
        b = lib.by_name.get(t)
        m = b and t not in gone and COPY.search(b.text)
        if m and lib.resolve(m[1], b).name in plan.new:
            statement = text[id(b)]
            text[id(b)] = statement.replace(m[2], m[1])
            count["counterexamples that now speak about the rule itself"] += 1

    # the proofs
    layout_path = ROOT / "data" / "layout-v2.tsv"
    layout = {}
    for line in layout_path.read_text(encoding="utf-8").splitlines():
        cells = line.split("\t")
        if len(cells) == 6 and cells[0].startswith("integration."):
            layout[cells[0]] = cells
    graph = {lib.module(p): imports_of("".join(b.text for b in bs)) for p, bs in lib.files.items()}

    def imports(a: str, b: str) -> bool:
        """Whether the module `a` imports `b`, through others too."""
        seen, todo = set(), [a]
        while todo:
            m = todo.pop()
            if m == b:
                return True
            if m not in seen:
                seen.add(m)
                todo += graph.get(m, [])
        return False
    broken = set(plan.broken)
    kept = {r for r, t, _ in plan.keep if t not in broken}
    added, moved = collections.defaultdict(list), {}
    for rule, form, b in sorted(plan.promote, key=lambda z: (z[0], z[1])):
        decl, target = layout[rule][4], layout[rule][3]
        name = f"{decl}_{form}"
        if name in broken or b["theorem"] not in lib.by_name:
            count["proofs left out"] += 1
            continue
        source = lib.module(lib.by_name[b["theorem"]].path)
        if source != target and not imports(target, source):
            if target not in graph or imports(source, target):  # the proof goes where the variant is
                if rule in kept or source.rsplit(".", 1)[0] != target.rsplit(".", 1)[0]:
                    print("left out:", name, "from", b["theorem"])
                    count["proofs left out"] += 1
                    continue
                moved[rule] = target = source
            else:
                needs[target].add(source)
                graph[target] = graph[target] + [source]
        added[target].append(lean_terms.follows(
            decl, b["theorem"], b["other"], form.startswith("fractional_"), form.split("_")[-1],
            b["new"], b["use"], name, lib.unfold(lib.by_name[decl]),
            lib.unfold(lib.by_name[b["other"]])))
        needs[target] |= {HELPER, lib.module(lib.by_name[decl].path)} - {target}
        count["proofs added"] += 1

    changed = 0
    for path, blocks in lib.files.items():
        before = "".join(b.text for b in blocks)
        after = "".join(text[id(b)] for b in blocks)
        m = lib.module(path)
        if m in added:
            after = after.rstrip() + "\n" + HEAD + "\n".join(added[m])
        for i in sorted(needs.get(m, ())):
            after = add_import(after, i)
        if after != before:
            changed += 1
            if write:
                path.write_text(re.sub(r"\n{4,}", "\n\n\n", after), encoding="utf-8")
    count["files changed"] = changed
    if moved:
        lines = layout_path.read_text(encoding="utf-8").splitlines()
        for k, line in enumerate(lines):
            cells = line.split("\t")
            if cells[0] in moved:
                cells[3] = moved[cells[0]]
                lines[k] = "\t".join(cells)
        if write:
            layout_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    count["rules whose proofs module changed"] = len(moved)

    # a test about a counterexample that is gone
    test = ROOT / "OSRTest" / "Rubi23Counterexample.lean"
    if write and "OSR.Rubi.S2_3.listRule1_counterexample_real" in gone:
        test.unlink(missing_ok=True)

    # the notes
    notes = rule_notes.read()
    complex_proved = {r for r, form, b in plan.promote
                      if form.endswith("complex") and f"{layout[r][4]}_{form}" not in broken}
    refuted = {r for r in kept}
    for rule in plan.decl:
        old_notes = [n for n in notes.get(rule, []) if not (
            rule in complex_proved and n.startswith("complex: not proved"))]
        if h := plan.heads.get(plan.decl[rule]):
            old_notes = [h["note"] if n.startswith("v2: the rule uses") else n for n in old_notes]
        notes[rule] = old_notes + plan.notes[rule]
    for rule, ns in notes.items():
        for k, n in enumerate(ns):
            m = re.search(r" (?:This corrected variant is not RUBI's rule as stated: it excludes the degenerate case of "
                          r"the counterexample to (integration\.\w+), which stays refuted\.|"
                          r"(integration\.\w+) remains in the catalogue as refuted; it also allows the excluded values, "
                          r"at which its result is not an antiderivative of the integrand or is not defined\.)", n)
            base = m and (m[1] or m[2])
            if base in plan.decl and base not in refuted:
                ns[k] = n[:m.start()] + (f" {base} itself has the conditions that RUBI's pattern implies.") + n[m.end():]
                count["variant notes changed"] += 1
    if write:
        rule_notes.write(notes)

    # the rows of data/complex-special-points.tsv whose counterexample is gone
    path = ROOT / "data" / "complex-special-points.tsv"
    left = {(r, "fractional" in t) for r, t, d in plan.keep if d == "complex" and t not in broken}
    lines = path.read_text(encoding="utf-8").splitlines()
    out = []
    for line in lines:
        cells = line.split("\t")
        if cells[0] in plan.decl and (cells[0], cells[1] != "v1") not in left:
            count["special points removed"] += 1
        else:
            out.append(line)
    if write:
        path.write_text("\n".join(out) + "\n", encoding="utf-8")
    for k, v in count.items():
        print(f"{v:6} {k}")


if __name__ == "__main__":
    main()
