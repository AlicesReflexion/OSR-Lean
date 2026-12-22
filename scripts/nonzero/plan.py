#!/usr/bin/env python3
"""Plan the nonzero conditions of the older rules: what `apply.py` writes into the Lean files.

Rubi's patterns never bind a factor, an exponent, or a term without a default to 0, nor the base
of a power to 1 (`rubi_shapes.nonzero`).  The rules stated before that reading allow those
values.  For every Integration rule that is not proved as it is stated, the plan has the
conditions that the pattern implies and the statement lacks, and

* `drop`: its counterexamples that these conditions exclude;
* `keep`: its counterexamples that meet them too;
* `promote`: the theorems about another record that also prove it.

Usage: python3 scripts/nonzero/plan.py EXPORT_DIR   (the exports of the commit to change)
"""
from __future__ import annotations

import collections
import json
import math
import pathlib
import random
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import lean_terms  # noqa: E402
import rubi_shapes  # noqa: E402
import rule_notes  # noqa: E402
import state_rubi_rules as g  # noqa: E402
from witness import Witnesses, holds, number  # noqa: E402

si = g.si
PLAN = pathlib.Path(__file__).with_name("plan.tsv")
VARIANT = ("strengthened", "corrected")
# Rules whose counterexamples have a witness that witness.py cannot read, read by hand: it meets the
# new conditions.  Every other unread witness has a parameter that these conditions exclude.
READ_BY_HAND = {"integration." + i for i in """
    release4173_1_1_2_4_r2 release4173_1_1_2_4_r3 release4173_1_1_2_6_r19 release4173_2_3_r83
    release4173_3_5_r41 source_4_7_4_r24 source_4_7_4_r25 release4173_5_1_3_r11
    release4173_5_1_3_r12 release4173_5_1_3_r15 release4173_5_1_3_r16 release4173_5_1_4_r9
    release4173_5_1_4_r10 release4173_7_1_3_r6 release4173_7_1_3_r8 release4173_7_1_4_r5
    release4173_7_2_4_r8 release4173_7_3_7_r20 release4173_7_3_7_r22""".split()}
FULL_FORM_HEADS = {
    "Log": "ln", "Asin": "arcsin", "Acos": "arccos", "Atan": "arctan", "Acot": "arccot",
    "Asec": "arcsec", "Acsc": "arccsc", "Asinh": "arcsinh", "Acosh": "arccosh",
    "Atanh": "arctanh", "Acoth": "arccoth", "Asech": "arcsech", "Acsch": "arccsch"}


# --- canonical terms: ("n", k), ("v", name), ("+", [..]), ("*", [..]), ("^", b, e), ("f", head, [..])

def nary(op: str, args: list):
    unit = ("n", 0 if op == "+" else 1)
    flat = []
    for a in args:
        flat += a[1] if a[0] == op else [a]
    if op == "*" and ("n", 0) in flat:
        return ("n", 0)
    flat = sorted((a for a in flat if a != unit), key=repr)
    return unit if not flat else flat[0] if len(flat) == 1 else (op, flat)


def power(a, b):
    return a if b == ("n", 1) else ("^", a, b)


def of_json(t: dict):
    k = t["kind"]
    if k == "OMI":
        return ("n", int(t["integer"]))
    if k == "OMV":
        return ("v", t["name"])
    if k == "OMS":
        return ("c", t["name"])
    if k == "OMA" and "name" in t["applicant"]:
        f, a = t["applicant"]["name"], [of_json(z) for z in t["arguments"]]
        if f in ("plus", "times"):
            return nary("+" if f == "plus" else "*", a)
        return power(*a) if f == "power" else ("f", f.lower(), a)
    return ("?", json.dumps(t, sort_keys=True))


def of_full_form(t):
    if isinstance(t, int):
        return ("n", t)
    if isinstance(t, str):
        if re.fullmatch(r"-?\d+", t):
            return ("n", int(t))
        return ("c", t.lower()) if t in ("E", "Pi") else ("v", g.vname(t))
    h, a = t[0], [of_full_form(z) for z in t[1:]]
    if h in ("Add", "Multiply"):
        return nary("+" if h == "Add" else "*", a)
    if h == "Power":
        return power(*a)
    if h == "Sqrt":
        return ("f", "root", [a[0], ("n", 2)])
    return ("f", FULL_FORM_HEADS.get(h, h).lower(), a)


def wildcards(t, out: set) -> set:
    if isinstance(t, list):
        for z in t[1:]:
            wildcards(z, out)
    elif isinstance(t, str) and t[-1:] in "_." and t[0].isalpha():
        out.add(g.vname(t))
    return out


def applied(t, out: set) -> set:
    """The heads (in lower case) that occur in a canonical term."""
    if isinstance(t, (tuple, list)):
        if len(t) == 3 and t[0] == "f":
            out.add(t[1])
        for z in t:
            applied(z, out)
    return out


# --- does a set of conditions imply another one?

UNDEFINED = object()


def value(t, env: dict):
    k = t[0]
    if k == "n":
        return complex(t[1])
    if k == "v":
        return env.setdefault(t[1], complex(random.uniform(.3, 3), random.uniform(-1, 1)))
    if k == "+":
        return sum(value(z, env) for z in t[1])
    if k == "*":
        return math.prod(value(z, env) for z in t[1])
    if k == "^":
        return value(t[1], env) ** value(t[2], env)
    key = repr(t)  # any other term: one unknown
    return env.setdefault(key, complex(random.uniform(.3, 3), random.uniform(-1, 1)))


def variables(t, out: set) -> set:
    if isinstance(t, (tuple, list)):
        if len(t) == 2 and t[0] == "v":
            out.add(t[1])
        else:
            for z in t:
                variables(z, out)
    return out


def minus(a, b):
    return nary("+", [a, nary("*", [("n", -1), b])])


def factors(t) -> list:
    if t[0] == "*":
        return [f for z in t[1] for f in factors(z)]
    if t[0] == "^" or t[0] == "f" and t[1] == "root":
        return factors(t[1] if t[0] == "^" else t[2][0])
    return [] if t[0] == "n" and t[1] else [t]


class Facts:
    """The conditions of a rule, as canonical (relation, arguments)."""

    def __init__(self, conditions: list):
        self.source = conditions
        self.conditions = [self.read(c) for c in conditions]
        self.envs = []
        for seed in range(3):
            random.seed(seed)
            env: dict = {}
            for c in self.conditions:
                if c[0] != "eq":
                    continue
                for a, b in (c[1], c[1][::-1]):
                    if a[0] == "v" and a[1] not in env and repr(a) not in repr(b):
                        env[a[1]] = value(b, env)
                        break
            self.envs.append(env)
        self.nonzero = []
        for h, a in self.conditions:
            if h in ("neq", "gt"):
                self.nonzero += factors(minus(*a))

    @staticmethod
    def read(c: dict):
        h = c["applicant"]["name"]
        if h in ("or", "and"):
            return h, [Facts.read(z) for z in c["arguments"]]
        return h, [of_json(z) for z in c["arguments"]]

    def is_nonzero(self, t) -> bool:
        v = [value(t, e) for e in self.envs]
        for f in self.nonzero:
            w = [value(f, e) for e in self.envs]
            if all(abs(z) > 1e-9 for z in v + w):
                q = [a / b for a, b in zip(v, w)]
                if abs(q[0] - q[1]) + abs(q[0] - q[2]) < 1e-7 * abs(q[0]):
                    return True
        return self.fails_at_root(t)

    def fails_at_root(self, t) -> bool:
        """`t` is linear in one parameter, and a condition is false at its zero."""
        names = variables(t, set())
        if len(names) != 1 or applied(t, set()):
            return False
        v = names.pop()
        a, b, c = (value(t, {v: complex(k)}) for k in (0, 1, 2))
        if abs(c - 2 * b + a) > 1e-9 or abs(b - a) < 1e-9:
            return False
        root = -a / (b - a)
        return any(holds(c, lambda n: root if n == v else None) is False for c in self.source)

    def implies(self, c) -> bool:
        if c in self.conditions:
            return True
        if c[0] == "or":
            return any(self.implies(z) for z in c[1])
        if c[0] == "and":
            return all(self.implies(z) for z in c[1])
        return c[0] == "neq" and all(self.is_nonzero(f) for f in factors(minus(*c[1])))


# --- the plan

def neq(v: str, k: int) -> dict:
    return {"kind": "OMA", "applicant": {"kind": "OMS", "cd": "relation1", "name": "neq"},
            "arguments": [{"kind": "OMV", "name": v}, {"kind": "OMI", "integer": k}]}


def content(rule: dict) -> str:
    return json.dumps([rule["pattern"], rule["replacement"]], sort_keys=True)


def main() -> None:
    export = pathlib.Path(sys.argv[1])
    rules = json.load(open(export / "integration.osr.json"))["rules"]
    fractional = collections.defaultdict(list)
    for r in json.load(open(export / "integration.fractional_powers.json"))["records"]:
        fractional[r["id"]] += r["verification"]
    notes = rule_notes.read()
    lists = {True: g.load_tsv_index(ROOT / "data" / "rubi-release-rules.tsv"),
             False: g.load_tsv_index(ROOT / "data" / "rubi-rules.tsv")}
    layout = {}
    for line in (ROOT / "data" / "layout-v2.tsv").read_text().splitlines():
        cells = line.split("\t")
        if len(cells) == 6 and cells[0].startswith("integration."):
            layout[cells[0]] = cells[4]
    witnesses = Witnesses(ROOT)
    proofs = {r["id"]: r["verification"] + fractional[r["id"]] for r in rules}
    proved = {i: [v for v in vs if v["status"] == "proved"] for i, vs in proofs.items()}
    same = collections.defaultdict(list)
    for r in rules:
        if proved[r["id"]]:
            same[content(r)].append(r)

    out, count = [], collections.Counter()
    for r in rules:
        i = r["id"]
        if i.endswith("_nondegenerate") or any(n.startswith(VARIANT) for n in notes.get(i, [])):
            continue
        done = {v["domain"] for v in proved[i]}
        if done:
            open_ = {v["domain"] for v in proofs[i] if v["status"] != "unsupported"} - done
            if open_:
                out.append((i, "one-domain", " ".join(sorted(done)), ""))
            count["proved in one domain" if open_ else "proved"] += 1
            continue
        path, n, release = si.parse_legacy(r["legacy_id"])
        source = lists[release][(path, n)]
        P, C, R = (si.parse_full_form(t) for t in source[1:4])
        x = g.vname(P[2])
        names = wildcards(P, set()) - {x}
        own = {v["name"] for v in r["variables"]}
        heads = applied(of_json(r["pattern"]["arguments"][0]["object"]), set())
        functions = {w for w in names if w.lower() in heads}
        linear = {w: [] for w in names - own - functions}
        given = set()
        for c in r["conditions"]:
            a = c["arguments"]
            if c["applicant"]["name"] == "neq" and a[0]["kind"] == "OMV" and a[1]["kind"] == "OMI":
                given.add((a[0]["name"], int(a[1]["integer"])))
        cs = C[1:] if isinstance(C, list) and C[0] == "List" else [C]
        new, why = rubi_shapes.nonzero(P, P, cs, R, x, functions, linear, given)
        degrees = [c for c in new if not isinstance(c[1], str)]
        new = [c for c in new if isinstance(c[1], str)]
        if degrees:
            stated = any(n.startswith("nonzero:") and "leading coefficient" in n for n in notes[i])
            count["condition on a leading coefficient, " + ("stated" if stated else "NOT STATED")] += 1
            if not stated:
                d = g.translate_rule(source[1:], r["legacy_id"])
                extra = [g.lean_cond(c) for c in d["conditions"]]
                extra = [c for c in extra if c.startswith(".ne (.bind ") and '"Expon"' in c]
                if not extra:  # the conditions fix the degree
                    count["the degree is given"] += 1
                else:
                    out.append((i, "degree", layout[i], json.dumps(
                        {"conditions": extra, "heads": [g.HEADS[h][0] for h in d["heads"]],
                         "imports": g.rule_imports(d), "note": g.findings_v2(d)[0]})))
                    out += [(i, "note", n, "") for n in why if "leading coefficient" in n]
            why = [n for n in why if "leading coefficient" not in n]
        kind = "core v2" if any(n.startswith("v2:") for n in notes.get(i, [])) else "v1"
        if not new:
            count[f"{kind}: nothing to add"] += 1
            continue
        count[f"{kind}: changed"] += 1
        out.append((i, "conditions", layout[i], " ".join(f"{v}≠{k}" for _, v, k in new)))
        out += [(i, "note", n, "") for n in why]
        for v in proofs[i]:
            if v["status"] != "counterexample":
                continue
            env, how = witnesses.read(v["theorem"], v["module"], r)
            verdict = "keep" if i in READ_BY_HAND else "drop"
            if env is not None:
                values = [(number(env[0].get(name, env[1])), k) for _, name, k in new]
                if any(z is not None and z == k for z, k in values):
                    verdict = "drop"
                elif all(z is not None for z, _ in values):
                    verdict = "keep"
            count[f"{v['domain']} counterexample: {verdict}"] += 1
            out.append((i, verdict, v["theorem"], v["domain"]))
        facts = Facts(r["conditions"] + [neq(v, k) for _, v, k in new])
        best = {}
        for q in same[content(r)]:
            theirs = [Facts.read(c) for c in q["conditions"]]
            if not all(facts.implies(c) for c in theirs):
                count["a proved record with more conditions"] += 1
                out.append((i, "stronger-variant", q["id"], ""))
                continue
            equal = len(theirs) == len(facts.conditions) and all(c in theirs for c in facts.conditions)
            new, seen = [], set()
            for c, t in zip(q["conditions"], theirs):
                if t not in facts.conditions:
                    new.append(lean_terms.cond(c))
                    seen |= variables(t, set())
            use = [lean_terms.cond(c) for c, t in zip(facts.source, facts.conditions)
                   if new and variables(t, set()) & seen]
            for v in proved[q["id"]]:
                key = (v["statement"].split()[0] == "OSR.Calculus.CRule.HoldsF", v["domain"])
                if key not in best or len(new) < len(best[key]["new"]):
                    best[key] = {"other": layout[q["id"]], "theorem": v["theorem"], "same": equal,
                                 "new": new, "use": use}
        for (family, domain), b in best.items():
            out.append((i, "promote", f"{'fractional_' if family else ''}{domain}",
                        json.dumps(b, sort_keys=True)))
        for domain in {d for _, d in best}:
            count[f"{domain}: proved by another record"] += 1
    PLAN.write_text("# Written by plan.py, read by apply.py: rule id, action, argument, detail.\n"
                    + "".join("\t".join(row) + "\n" for row in out), encoding="utf-8")
    for k, v in sorted(count.items()):
        print(f"{v:6} {k}")


if __name__ == "__main__":
    main()
