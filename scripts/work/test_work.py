#!/usr/bin/env python3
"""Tests of the work-list, claims and scratch tools: `python3 scripts/work/test_work.py`."""

from __future__ import annotations

import datetime as dt
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(1, str(Path(__file__).resolve().parent.parent))
import claims  # noqa: E402
import extra_conditions  # noqa: E402
import fullform as ff  # noqa: E402
import layout  # noqa: E402
import scratch  # noqa: E402
import work_lists  # noqa: E402

D = dt.date


def om(symbol: str, *args) -> dict:
    """symbol(args) as OpenMath JSON; a string is a variable, a number an integer."""
    cd, name = symbol.split("#")
    return {"kind": "OMA", "applicant": {"kind": "OMS", "cd": cd, "name": name}, "arguments": [
        a if isinstance(a, dict) else {"kind": "OMI", "integer": a} if isinstance(a, int)
        else {"kind": "OMV", "name": a} for a in args]}


class ExtraConditions(unittest.TestCase):
    def extra(self, base: list, variant: list, marker: str = "strengthened: x") -> str:
        rules = [{"id": "r1", "legacy_id": "l", "conditions": base, "findings": []},
                 {"id": "r1_more", "legacy_id": "l", "conditions": variant, "findings": [marker]}]
        return extra_conditions.extra_text(rules[1], {r["id"]: r for r in rules})

    def test_added_condition_is_named(self):
        b, d = om("relation1#neq", "b", 0), om("relation1#neq", om("arith1#plus", "m", 1), 0)
        self.assertEqual(self.extra([b], [b, d]), "m + 1 ≠ 0")

    def test_condition_that_follows_is_not_extra(self):
        b, d = om("relation1#neq", "b", 0), om("relation1#gt", "d", 0)
        product = om("relation1#neq", om("arith1#times", "b", "d"), 0)
        self.assertEqual(self.extra([b, d], [product, om("logic1#or", b, om("relation1#eq", "m", 0))]), "")
        self.assertEqual(self.extra([b], [product]), "b d ≠ 0")

    def test_points_left_out_are_not_extra(self):
        self.assertEqual(self.extra([], [om("osr1#off_cut_real", "x")]), "")

    def test_other_variants_have_none(self):
        self.assertEqual(self.extra([], [om("relation1#neq", "b", 0)], "corrected: x"), "")


class FullForm(unittest.TestCase):
    def test_exponents(self):
        rule = work_lists.Rule(tree=(ff.parse("Int[Power[Add[a_, Multiply[b., x_]], m.], x_symbol]"),
                                     ff.parse("{FreeQ[{a, b, m}, x], IGtQ[m, 0]}"),
                                     ff.parse("Power[x, 2]")))
        self.assertTrue(work_lists.exponent_signal(rule).startswith("integer exponents only"))
        rule.tree = (rule.tree[0], ff.parse("{FreeQ[{a, b, m}, x]}"), rule.tree[2])
        self.assertIn("symbolic exponent (m)", work_lists.exponent_signal(rule))
        half = ff.parse("Int[Power[x_, Rational[1, 2]], x_symbol]")
        self.assertEqual(ff.exponent_symbols(half), (set(), True))

    def test_heads(self):
        t = ff.parse("Multiply[x, Int[Power[x, -1], x], Subst[Int[y, y], y, x]]")
        self.assertEqual(ff.count_head(t, "Int"), 2)
        self.assertEqual(ff.size(ff.parse("Add[a, b]")), 3)


class Layout(unittest.TestCase):
    def test_fixture(self):
        placements = layout.read(layout.FIXTURE)
        self.assertTrue(placements)
        for p in placements.values():
            self.assertTrue(p.proofs_module.startswith("OSR.Rubi.C"))
            self.assertTrue(p.path.endswith(".lean"))
            self.assertTrue(all(t.startswith(p.rule_declaration + "_") for t in p.theorems))
        modules = {}
        for p in placements.values():
            base = p.rule_declaration.removesuffix("_nondegenerate").removesuffix("_corrected")
            modules.setdefault(p.proofs_module, set()).add(base)
        # 25 rules per module; a rule with several records counts once
        self.assertTrue(all(len(v) <= layout.CHUNK for v in modules.values()))


def issue(n, who, title, day):
    return {"number": n, "title": title, "author": {"login": who}, "createdAt": f"2027-01-{day:02d}T10:00:00Z"}


def pr(n, who, unit, day):
    return {"number": n, "author": {"login": who}, "title": f"Proofs of {unit}", "body": "",
            "updatedAt": f"2027-01-{day:02d}T10:00:00Z", "files": []}


class Claims(unittest.TestCase):
    unit = "C1.S1_1_1_2.Proofs2"

    def test_first_come(self):
        out, actions = claims.sync({}, [issue(2, "bob", f"Claim {self.unit}", 2),
                                        issue(1, "ann", f"Claim OSR/Rubi/C1/S1_1_1_2/Proofs2.lean", 1)],
                                   [], D(2027, 1, 2), set(), None)
        self.assertEqual(out[self.unit].handle, "ann")
        self.assertTrue(any(a.startswith("refuse #2") for a in actions))

    def test_limit_for_newcomers(self):
        issues = [issue(1, "ann", "Claim C1.S1_1_1_2.Proofs1", 1), issue(2, "ann", f"Claim {self.unit}", 1)]
        out, _ = claims.sync({}, issues, [], D(2027, 1, 1), set(), None)
        self.assertEqual(len(out), 1)
        out, _ = claims.sync({}, issues, [], D(2027, 1, 1), {"ann"}, None)
        self.assertEqual(len(out), 2)

    def test_lapse(self):
        held = {self.unit: claims.Claim(self.unit, "ann", D(2027, 1, 1), 1)}
        issues = [issue(1, "ann", f"Claim {self.unit}", 1)]
        out, _ = claims.sync(held, issues, [], D(2027, 1, 3), set(), None)
        self.assertIn(self.unit, out)
        out, actions = claims.sync(held, issues, [], D(2027, 1, 5), set(), None)
        self.assertNotIn(self.unit, out)
        self.assertTrue(actions[0].startswith("lapse"))
        out, _ = claims.sync(held, issues, [pr(9, "ann", self.unit, 10)], D(2027, 1, 20), set(), None)
        self.assertIn(self.unit, out)
        out, _ = claims.sync(held, issues, [pr(9, "ann", self.unit, 2)], D(2027, 1, 20), set(), None)
        self.assertNotIn(self.unit, out)

    def test_roundtrip(self):
        c = {self.unit: claims.Claim(self.unit, "ann", D(2027, 1, 1), 7)}
        path = Path(self._testMethodName + ".tsv")
        try:
            path.write_text(claims.render(c))
            self.assertEqual(claims.read(path), c)
        finally:
            path.unlink()

    def test_scope(self):
        held = {self.unit: claims.Claim(self.unit, "ann", D(2027, 1, 1))}
        ok = [("M", "OSR/Rubi/C1/S1_1_1_2/Proofs2.lean"), ("A", "OSR/Rubi/C1/S1_1_1_2/Lemmas/Scaling.lean"),
              ("A", "OSR/Toolkit/PowerSums.lean")]
        self.assertEqual(claims.scope("ann", ok, held), [])
        bad = [("M", "OSR/Rubi/C1/S1_1_1_2/Proofs1.lean"), ("M", "OSR/Rubi/C1/S1_1_1_2/Stated.lean"),
               ("M", "OSR/Rubi/C1/S1_1_1_2/Lemmas.lean"), ("M", "justfile"),
               ("A", "OSR/Rubi/C1/S1_1_1_3/Lemmas/Other.lean"), ("M", "OSR/Toolkit/Existing.lean")]
        self.assertEqual(len(claims.scope("ann", bad, held)), len(bad))
        self.assertEqual(len(claims.scope("bob", ok[:1], held)), 1)


    def test_split_unit_names(self):
        self.assertEqual(claims.find_units("Claim C1.S1_1_1_3.Proofs5_2"), ["C1.S1_1_1_3.Proofs5_2"])
        self.assertEqual(claims.find_units("OSR/Rubi/C7/S7_3_3List/Proofs.lean"), ["C7.S7_3_3List.Proofs"])

    def test_new_variants(self):
        head = "\t".join(layout.COLUMNS) + "\n"
        rest = "1.1.1.2\tOSR.Rubi.C1.S1_1_1_2.Stated\tOSR.Rubi.C1.S1_1_1_2.Proofs2"

        def row(rid, decl):
            decl = "OSR.Rubi.S1_1_1_2." + decl
            return f"{rid}\t{rest}\t{decl}\t{decl}_real {decl}_complex\n"
        parent, last = row("integration.x_r5", "rule5"), row("integration.x_r6", "rule6")
        variant = row("integration.x_r5_nondegenerate", "rule5_nondegenerate")
        base = head + parent + last
        note = "integration.x_r5_nondegenerate\tstrengthened: b is not zero.\n"
        held = {self.unit: claims.Claim(self.unit, "ann", D(2027, 1, 1))}
        rows, notes = claims.LAYOUT_PATH, claims.NOTES_PATH

        def problems(new_rows, new_notes="", who="ann"):
            texts = {rows: (base, new_rows), notes: ("# notes\n", "# notes\n" + new_notes)}
            return claims.scope(who, [("M", rows), ("M", notes)], held, texts)
        self.assertEqual(problems(head + parent + variant + last, note), [])
        self.assertTrue(problems(head + parent + variant + last, note, who="bob"))
        self.assertTrue(problems(head + variant + last, note))                      # parent removed
        self.assertTrue(problems(head + last + parent + variant, note))             # rows moved
        self.assertTrue(problems(base + row("integration.x_r7", "rule7")))          # not a variant
        self.assertTrue(problems(base + variant.replace("Proofs2", "Proofs3")))     # other module
        self.assertTrue(problems(base + variant.replace("rule5_nondegenerate_real", "rule6_real")))
        self.assertTrue(problems(base, note))                                       # note without row
        self.assertTrue(problems(base + variant, "=9\tshared\n"))
        self.assertTrue(claims.scope("ann", [("M", rows)], held))                   # texts not given


class Scratch(unittest.TestCase):
    def test_render(self):
        p = next(iter(layout.read(layout.FIXTURE).values()))
        name, text = scratch.render(p, "real", "fractional")
        self.assertIn(f"theorem {name} : ", text)
        self.assertIn(".HoldsF .real", text)
        self.assertNotIn("sorry", text)
        self.assertIn(f"public import {p.stated_module}", text)


if __name__ == "__main__":
    unittest.main()
