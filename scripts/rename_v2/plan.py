#!/usr/bin/env python3
"""Plan the core v2 layout and rename (docs/core-v2.md, "Layout and names").

    python3 scripts/rename_v2/plan.py [--ilean DIR]

Reads the status data (`site/data.json`: every Rubi rule of every section, the ids of the
rules stated for it and the theorems about them), the sources (rule declarations), and the
`.ilean` files of a build of the old tree (declaration ranges and resolved references; default
`.lake/build/lib/lean`).  Writes

* `data/layout-v2.tsv`: one row per rule id: section, stated module, proofs module, rule
  declaration, the theorem names the exporter looks up (the contract of
  `scripts/work/layout.py`);
* `data/rename-v2.tsv`: old name, new name, old module, new module, kind, for every rule
  declaration and every catalogue theorem.

Conventions: a section `1.1.1.2` is the namespace `OSR.Rubi.S1_1_1_2` and the directory
`OSR/Rubi/C1/S1_1_1_2/`; a section in Rubi 4.16.1 numbering whose number the release reuses
gets the suffix `List` (`S7_3_4List`).  A release rule is `rule<n>`, a rule of the later list
(4.16.1 or the conversion's list) `listRule<n>`; a variant adds `_<qualifier>` (lowerCamelCase,
full words, `QUALIFIERS`).  Proofs modules hold 25 rules each, in one order: release rules by
number, then list rules by number (`Proofs` if the section has at most 25, else
`Proofs1`, `Proofs2`, …).  Exits 1 on any name collision.
"""
from __future__ import annotations

import argparse
import collections
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
# the tree the plan is made for (the old layout); `--source DIR` when the working tree has moved on
SOURCE = ROOT
CHUNK = 25
# units too heavy for one module (build time of the full rebuild, 12-21: about 850 s and 750 s,
# each alone on the build's critical path): split into this many modules `Proofs<k>_<j>`
SPLIT_UNITS = {"OSR.Rubi.C1.S1_1_1_3.Proofs5": 5, "OSR.Rubi.C6.S6_7_6.Proofs1": 5}
KIND_ORDER = {"r": 0, "o": 1, "l": 2}
COLUMNS = ["id", "section", "stated_module", "proofs_module", "rule_declaration", "theorems"]

# Id qualifiers, spelled out in full words.  An id's middle tag (`rubi_7_3_4_misc_r21`) and its
# tail (`…_r20_nondegenerate_corrected`) both become qualifiers.
QUALIFIERS = {
    "misc": "miscellaneous", "expo": "exponent", "norm": "normalized", "pow": "power",
    "exp": "exponential", "old": "old", "u": "u", "p": "p", "x": "x", "y": "y",
    "nondeg": "nondegenerate", "corr": "corrected",
}
SUFFIXES = ["real", "complex", "fractional_real", "fractional_complex", "v2_real", "v2_complex",
            "v2fractional_real", "v2fractional_complex", "counterexample_real",
            "counterexample_complex", "fractional_counterexample_real",
            "fractional_counterexample_complex"]

ID_RE = re.compile(r"^(release4173|rubi|source)_((?:\d+|[a-z])(?:_(?:\d+|[a-z]))*?)_"
                   r"(?:([a-z]+)_)?r(\d+)(?:_(.*))?$")


def camel(words: list[str]) -> str:
    words = [w for w in words if w]
    if not words:
        return ""
    out = [words[0] if words[0][:1].islower() and words[0] not in QUALIFIERS
           else QUALIFIERS.get(words[0], words[0])]
    out += [QUALIFIERS.get(w, w)[:1].upper() + QUALIFIERS.get(w, w)[1:] for w in words[1:]]
    return "".join(out)


def section_ident(sec: dict) -> str:
    return "S" + sec["num"].replace(".", "_") + ("List" if sec.get("old") else "")


def qualifier(rid: str, n: int, kind: str, single: bool, sec: str = "",
              alias_ok: bool = True) -> str:
    """The qualifier of an interchange id (without `integration.`) of rule `n` of kind `kind`
    in section `sec`.  An id of the other numbering stated for the same rule (a release rule
    also stated from the list) is qualified by its own number: `rule12_listRule12Section1_1_3_5`."""
    m = ID_RE.match(rid)
    if m:
        origin, digits, tag, num, tail = m.groups()
        words = []
        list_id = origin in ("rubi", "source")
        if alias_ok and ((kind == "r") == list_id or digits != sec.replace(".", "_") or
                         int(num) != n):
            alias = ("listRule" if list_id else "releaseRule") + num
            if digits != sec.replace(".", "_"):
                alias += "Section" + digits
            words.append(alias)
        rest = []
        if origin == "source":
            rest.append("source")
        if tag:
            rest.append(tag)
        if tail:
            rest += tail.split("_")
        return "_".join(x for x in words + [camel(rest)] if x)
    # a hand-named id: no qualifier when it is the only id of its rule
    return "" if single else camel(rid.split("_"))


def rule_declarations() -> dict[str, tuple[str, str]]:
    """Interchange id → (full declaration name, module), from the sources.  An id is a literal
    (`id := "integration.…"`) or another rule's id with a suffix (`id := r.id ++ "_…"`)."""
    decl_re = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:noncomputable\s+)?def\s+([\w.']+)"
                         r"\s*:\s*(?:OSR\.)?(?:Calculus\.)?CRule\s*(?::=|where)", re.M)
    lit_re = re.compile(r'id\s*:=\s*"integration\.([^"]+)"')
    ref_re = re.compile(r'id\s*:=\s*([\w.\']+)\.id\s*\+\+\s*"([^"]+)"')
    with_re = re.compile(r"^\s*\{\s*([\w.']+)\s+with")
    found = {}   # full decl -> (kind, data, module)
    short = collections.defaultdict(list)
    for path in sorted((SOURCE / "OSR").rglob("*.lean")):
        text = path.read_text()
        if "CRule" not in text:
            continue
        module = ".".join(path.relative_to(SOURCE).with_suffix("").parts)
        namespaces = [(m.start(), m.group(1)) for m in
                      re.finditer(r"^namespace\s+([\w.]+)", text, re.M)]
        decls = list(decl_re.finditer(text))
        for i, d in enumerate(decls):
            end = decls[i + 1].start() if i + 1 < len(decls) else len(text)
            nxt = re.search(r"^(?:theorem|lemma|def|end|namespace|section|/--)", text[d.end():end], re.M)
            body = text[d.end():d.end() + (nxt.start() if nxt else end - d.end())]
            ns = [n for pos, n in namespaces if pos < d.start()]
            full = (ns[-1] + "." if ns else "") + d.group(1)
            m = lit_re.search(body)
            r = ref_re.search(body)
            w = with_re.search(body)
            if m:
                found[full] = ("lit", m.group(1), module)
            elif r:
                found[full] = ("ref", (r.group(1), r.group(2)), module)
            elif w:
                found[full] = ("ref", (w.group(1), ""), module)
            else:
                continue
            short[d.group(1)].append(full)

    def resolve(full, depth=0):
        kind, data, _ = found[full]
        if kind == "lit":
            return data
        if depth > 5:
            return None
        base, suffix = data
        cands = [c for c in found if c == base or c.endswith("." + base)]
        if len(cands) != 1:
            return None
        b = resolve(cands[0], depth + 1)
        return None if b is None else b + suffix

    out = {}
    for full, (_, _, module) in found.items():
        rid = resolve(full)
        if rid:
            out.setdefault(rid, (full, module))
    return out


def ilean_decls(ilean_dir: Path) -> dict[str, str]:
    """Declaration name → module, from the `.ilean` files."""
    out = {}
    for p in ilean_dir.rglob("*.ilean"):
        try:
            data = json.loads(p.read_text())
        except (OSError, ValueError):
            continue
        for name in data.get("decls", {}):
            out.setdefault(name, data["module"])
    return out


def plan(ilean_dir: Path):
    status = json.loads((ROOT / "site" / "data.json").read_text())
    secs = status["sections"]
    by_sec = collections.defaultdict(list)
    for row in status["rows"]:
        by_sec[row["s"]].append(row)
    decls = rule_declarations()
    modules = ilean_decls(ilean_dir)
    layout, renames, problems = [], [], []
    taken: dict[str, str] = {}

    def claim(new: str, owner: str):
        if new in taken and taken[new] != owner:
            problems.append(f"collision: {new} for {owner} and {taken[new]}")
        taken[new] = owner

    for s in sorted(by_sec):
        sec = secs[s]
        ident = section_ident(sec)
        base = f"OSR.Rubi.C{sec['ch']}.{ident}"
        rows = sorted(by_sec[s], key=lambda r: (KIND_ORDER[r.get("k", "r")], r["n"]))
        split = len(rows) > CHUNK
        for i, row in enumerate(rows):
            proofs = f"{base}.Proofs{i // CHUNK + 1}" if split else f"{base}.Proofs"
            if proofs in SPLIT_UNITS:
                # balanced by the number of rule ids (each id has its own theorems)
                start = (i // CHUNK) * CHUNK
                weights = [max(1, len(r.get("recs", []))) for r in rows[start:start + CHUNK]]
                before = sum(weights[:i - start]) + weights[i - start] / 2
                parts = SPLIT_UNITS[proofs]
                proofs = f"{proofs}_{min(parts, int(before * parts / sum(weights)) + 1)}"
            stem = "rule" if row.get("k", "r") == "r" else "listRule"
            ids = sorted({r["id"] for r in row.get("recs", [])})
            if not ids:
                continue
            # an id of another numbering or section is named by its own number only where two
            # ids of the rule would otherwise get the same name
            base_q = {rid: qualifier(rid, row["n"], row.get("k", "r"), len(ids) == 1, sec["num"],
                                   alias_ok=False) for rid in ids}
            clash = collections.Counter(base_q.values())
            quals = {rid: base_q[rid] if clash[base_q[rid]] == 1 else
                     qualifier(rid, row["n"], row.get("k", "r"), len(ids) == 1, sec["num"])
                     for rid in ids}
            for rid in ids:
                q = quals[rid]
                decl = f"OSR.Rubi.{ident}.{stem}{row['n']}" + (f"_{q}" if q else "")
                claim(decl, rid)
                layout.append([f"integration.{rid}", sec["num"], f"{base}.Stated", proofs, decl,
                               " ".join(f"{decl}_{x}" for x in SUFFIXES)])
                if rid in decls:
                    old, mod = decls[rid]
                    renames.append([old, decl, mod, f"{base}.Stated", "rule"])
                else:
                    problems.append(f"no rule declaration found for {rid}")
            for rec in row.get("recs", []):
                q = quals[rec["id"]]
                decl = f"OSR.Rubi.{ident}.{stem}{row['n']}" + (f"_{q}" if q else "")
                ext = "_fractional" if rec.get("ext") else ""
                for dom, key in (("real", "R"), ("complex", "C")):
                    old = rec.get("t" + key)
                    if not old:
                        continue
                    kind = "_counterexample" if rec.get(key) == "r" else ""
                    new = f"{decl}{ext}{kind}_{dom}"
                    claim(new, old)
                    renames.append([old, new, modules.get(old, "?"), proofs, "theorem"])
    return layout, renames, problems


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--ilean", type=Path, default=ROOT / ".lake" / "ilean-cd398a4")
    ap.add_argument("--source", type=Path, default=ROOT)
    args = ap.parse_args()
    global SOURCE
    SOURCE = args.source
    layout, renames, problems = plan(args.ilean)
    out = ROOT / "data"
    with (out / "layout-v2.tsv").open("w") as f:
        f.write("# Generated by scripts/rename_v2/plan.py (core v2 layout); do not edit.\n")
        f.write("\t".join(COLUMNS) + "\n")
        for r in layout:
            f.write("\t".join(r) + "\n")
    seen = set()
    with (out / "rename-v2.tsv").open("w") as f:
        f.write("# Generated by scripts/rename_v2/plan.py; old name, new name, old module, "
                "new module, kind.\n")
        for r in renames:
            if r[0] in seen:
                continue
            seen.add(r[0])
            f.write("\t".join(r) + "\n")
    print(f"{len(layout)} layout rows, {len(seen)} renames, {len(problems)} problems")
    for p in problems[:40]:
        print("  " + p)
    return 1 if any(p.startswith("collision") for p in problems) else 0


if __name__ == "__main__":
    sys.exit(main())
