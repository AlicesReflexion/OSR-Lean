#!/usr/bin/env python3
"""Tests of the work-list, claims and scratch tools: `python3 scripts/work/test_work.py`."""

from __future__ import annotations

import datetime as dt
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(1, str(Path(__file__).resolve().parent.parent))
import check_mine  # noqa: E402
import parameters_kept  # noqa: E402
import claims  # noqa: E402
import extra_conditions  # noqa: E402
import fullform as ff  # noqa: E402
import implied  # noqa: E402
import layout  # noqa: E402
import rubi_readings  # noqa: E402
import scratch  # noqa: E402
import state_rubi_rules  # noqa: E402
import status_inventory  # noqa: E402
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
        return extra_conditions.extra_text(rules[1], {r["id"]: r for r in rules}, "R")

    def own(self, domain: str, *findings: str) -> str:
        """The extra conditions of a rule that is no variant, from its findings."""
        rule = {"id": "r1", "legacy_id": "l", "conditions": [], "findings": list(findings)}
        return extra_conditions.extra_text(rule, {"r1": rule}, domain)

    def test_added_condition_of_the_rule_itself(self):
        b, r = "added: b ≠ 0, RUBI's rule has no value without it", "added over ℂ: √(c) ≠ 0, RUBI's rule fails without it"
        self.assertEqual(self.own("R", "range: x", b, r), "b ≠ 0")
        self.assertEqual(self.own("C", b, r), "b ≠ 0; √(c) ≠ 0")
        self.assertEqual(self.own("C", "range: x", "added guards at every point."), "")
        with self.assertRaises(ValueError):
            self.own("R", "added: b ≠ 0")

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


class AddedConditions(unittest.TestCase):
    """scripts/implied.py, and the rows "added" and "follows" of data/condition-ranges.tsv."""

    a, b, c = (("var", v) for v in "abc")
    zero = ("int", 0)
    disc = ("app2", "add", ("pow", b, ("int", 2)),
            ("app2", "mul", ("app2", "mul", ("app2", "mul", ("int", -1), ("int", 4)), a), c))

    def test_simple_steps(self):
        minus = ("app2", "mul", ("app2", "mul", ("int", -1), self.a), ("pow", self.c, ("int", -1)))
        known = [("gt", self.zero, ("app2", "mul", self.a, self.c))]
        root = ("ne", ("app2", "root", minus, ("int", 2)), self.zero)
        self.assertTrue(implied.follows(("ne", self.a, self.zero), known, "R"))
        self.assertTrue(implied.follows(root, known, "R"))
        self.assertFalse(implied.follows(root, known, "C"))  # a = c = i: the root of -1
        self.assertTrue(implied.follows(("ne", ("app2", "add", self.a, ("int", 1)), self.zero),
                                        [("nint", self.a)], "C"))

    def test_what_does_not_follow(self):
        ne = [("ne", v, self.zero) for v in (self.a, self.b, self.c)]
        for domain in "RC":
            self.assertFalse(implied.follows(("ne", self.disc, self.zero), ne, domain))
            self.assertFalse(implied.follows(("ne", self.a, self.zero), [("or", ne[0], ne[1])], domain))
            self.assertFalse(implied.follows(("ne", self.a, self.zero), [("ge", self.a, self.zero)], domain))

    def test_many_alternatives(self):
        """Not all combinations are tried: these are 4^20."""
        known = [("or", ("or", ("int", ("var", f"p{i}")), ("int", ("var", f"q{i}"))),
                  ("or", ("nint", ("var", f"r{i}")), ("ne", ("var", f"s{i}"), self.zero))) for i in range(20)]
        self.assertFalse(implied.follows(("ne", self.a, self.zero), known, "R"))
        both = ("or", ("gt", self.a, self.zero), ("gt", self.zero, self.a))
        self.assertTrue(implied.follows(("ne", self.a, self.zero), [*known, both], "R"))

    def test_a_condition_without_a_row_is_an_error(self):
        rows, c = [("all", "NeQ[a, 0]", "-", "-", "")], ("ne", self.a, self.zero)
        with self.assertRaises(ValueError):
            state_rubi_rules.check_added("r1", rows, [c], [], {})
        added = ("added", "NeQ[a, 0]", "has no value", "has no value", "")
        state_rubi_rules.check_added("r1", [*rows, added], [c], [], {("added", "NeQ[a, 0]"): c})
        self.assertEqual(state_rubi_rules.added_notes(*added[1:4]),
                         ["added: a ≠ 0, RUBI's rule has no value without it"])
        with self.assertRaises(ValueError):  # it follows, so it must not be counted as added
            state_rubi_rules.check_added("r1", [*rows, added], [c], [c], {("added", "NeQ[a, 0]"): c})


class AnyRoot(unittest.TestCase):
    """Rules that RUBI chooses by the sign of a/b are stated for any root of it."""
    SECTION = "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:"

    def conditions(self, number: int) -> list:
        rules = state_rubi_rules.load_tsv_index(state_rubi_rules.ROOT / "data" / "rubi-rules.tsv")
        legacy = f"{self.SECTION}{number}"
        self.assertIn(rubi_readings.key(legacy), rubi_readings.ANY_ROOT)
        where, n = legacy.split(":", 1)[1].rsplit(":", 1)
        return state_rubi_rules.translate_rule(rules[(where, int(n))][1:], legacy, f"integration.rubi_1_1_3_1_r{n}")["conditions"]

    def test_the_square_of_the_quotient_is_a_condition_and_its_sign_is_none(self):
        kinds = [c[0] for c in self.conditions(54)]
        self.assertEqual(kinds.count("eq"), 1)  # b r^2 = -a s^2
        self.assertIn("ne", kinds)
        self.assertFalse({"gt", "lt", "ge", "le"} & set(kinds))

    def test_constants_that_need_no_relation(self):
        self.assertNotIn("eq", [c[0] for c in self.conditions(53)])

    def translate(self, legacy: str, name: str) -> dict:
        rules = state_rubi_rules.load_tsv_index(state_rubi_rules.ROOT / "data" / "rubi-rules.tsv")
        where, n = legacy.split(":", 1)[1].rsplit(":", 1)
        return state_rubi_rules.translate_rule(rules[(where, int(n))][1:], legacy, name)

    def test_the_other_factor_is_a_function(self):
        """`Fx` stands for any factor of the integrand, so it must not be a constant."""
        legacy = "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:87"
        rule = self.translate(legacy, "integration.rubi_1_4_1_r87")
        self.assertIn(("fn", "Fx", [("var", "x")]), rule["body"])
        self.assertNotIn("Fx", rule["independent"])

    def test_piecewise_linear_is_a_condition_for_each_function(self):
        legacy = "rubi:9 Miscellaneous/9.2 Piecewise linear functions:12"
        tests = [c for c in self.translate(legacy, "integration.rubi_9_2_piec_r12")["conditions"]
                 if c[0] == "pred" and c[1] == "osr1#piecewiseLinear"]
        self.assertEqual([len(c[3]) for c in tests], [1, 1])

    def test_the_cut_of_a_logarithm_with_a_constant_factor(self):
        legacy = "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:34"
        rule = self.translate(legacy, "integration.rubi_1_1_1_2_r34")
        factor = ("fn", "k", [("var", "a"), ("var", "b")])
        self.assertEqual([(c[1], c[2]) for c in rule["off_cut_complex"]], [("mul", factor)])
        self.assertIn(("ne", factor, ("int", 0)), rule["conditions"])
        self.assertEqual(rule["off_cut_real"], [])


class ProvedAsWritten(unittest.TestCase):
    """Must fail: a rule with an added condition counted as proved as RUBI writes it."""

    def test_added_condition_is_counted(self):
        counted = [{"id": "r1", "R": "p", "C": "p"}, {"id": "r2", "R": "u", "C": "p"}]
        extra = {("r1", "R"): "a ≠ 0", ("r1", "C"): "a ≠ 0"}
        self.assertEqual(status_inventory.only_with(counted[:1], extra, "R"), "a ≠ 0")
        self.assertEqual(status_inventory.only_with(counted, extra, "R"), "a ≠ 0")
        self.assertEqual(status_inventory.only_with(counted, extra, "C"), "")  # r2 is proved without it

    def test_a_proof_off_a_real_cut_is_on_part_of_the_domain(self):
        rule = {"conditions": [{"cd": "osr1", "name": "off_cut_real"}]}
        for proved in ("p", "pv"):
            self.assertEqual(status_inventory.on_part_of_domain(rule, proved), "pd")
            self.assertEqual(status_inventory.on_part_of_domain({"conditions": []}, proved), proved)
        self.assertEqual(status_inventory.on_part_of_domain(rule, "u"), "u")
        # The exporter writes this symbol only where Lean proves that no interval is left out.
        thin = {"conditions": [{"cd": "osr1", "name": "off_cut_real_thin"}]}
        self.assertEqual(status_inventory.on_part_of_domain(thin, "p"), "p")
        part, variant = {"id": "r1", "R": "pd"}, {"id": "r1_nondegenerate", "R": "p"}
        extra = {("r1_nondegenerate", "R"): "a ≠ 0"}
        self.assertTrue(status_inventory.variant_only([part, variant], extra, "R"))
        self.assertFalse(status_inventory.variant_only([part, variant], {}, "R"))
        self.assertFalse(status_inventory.variant_only([variant], extra, "R"))

    def test_not_examined_and_proved_is_an_error(self):
        stated, real = "NeQ[a, 0]", "can have no value"
        notes = state_rubi_rules.added_notes(stated, real, "not examined")
        self.assertEqual(notes, ["added over ℝ: a ≠ 0, RUBI's rule can have no value without it"])
        rule = {"id": "r1", "findings": [*notes, "range over ℂ: not examined; x"]}
        status_inventory.check_examined(rule, {"R": "p", "C": "u"})
        for proved in ("p", "pv", "pd"):
            with self.assertRaises(ValueError):
                status_inventory.check_examined(rule, {"R": "p", "C": proved})

    def test_not_examined_and_proved_stops_check_mine(self):
        ranges = ["# id", "r1\tadded\tNeQ[a, 0]\thas no value\tnot examined\tx", "r1\t*\t-\t-\tsufficient\t"]
        rows = ["r1\t1.1\tM\tP\tr1\tr1_fractional_real r1_v2fractional_complex r1_counterexample_complex"]
        self.assertEqual(check_mine.not_examined(ranges, rows, {"r1_fractional_real", "r1_counterexample_complex"}), [])
        self.assertEqual(check_mine.not_examined(ranges, rows, {"r1_v2fractional_complex"}),
                         [("r1", "ℂ", "NeQ[a, 0]")])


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


class CheckMine(unittest.TestCase):
    imports = {"L": [], "S": [], "P1": ["L", "S"], "P2": ["P1"], "Q": ["S"], "New": ["P2"]}
    old = {"L": 3, "P1": 10, "P2": 20, "Q": 5}

    def test_moved_rule_needs_an_import(self):
        imports = {"New": [], "Mid": ["New"], "A": ["Mid"], "B": [], "C": []}
        texts = {"New": "namespace OSR.Rubi.S1", "A": "Rubi.S1.rule2", "B": "namespace OSR.Rubi.S1\n#check rule2",
                 "C": "S1.rule20 S11.rule2"}
        self.assertEqual(check_mine.not_reached(imports, texts, {"OSR.Rubi.S1.rule2": "New"}),
                         [("B", "OSR.Rubi.S1.rule2", "New")])

    def test_dependents(self):
        self.assertEqual(check_mine.dependents(self.imports, "L"), {"P1", "P2", "New"})
        self.assertEqual(check_mine.dependents(self.imports, "New"), set())

    def test_old_theorems_are_counted_once(self):
        total, single = check_mine.rechecked(self.imports, self.old, ["L", "S"])
        self.assertEqual(total, 3 + 10 + 20 + 5)
        self.assertEqual(single, [(35, "S"), (33, "L")])
        self.assertEqual(check_mine.rechecked(self.imports, self.old, [])[0], 0)

    def test_links_between_sections(self):
        a, b = "OSR.Rubi.C1.S1_1_1_2", "OSR.Rubi.C1.S1_1_1_3"
        imports = {f"{a}.Proofs2": [f"{a}.Stated", f"{b}.Lemmas", f"{b}.RuleLemmas", "OSR.Rubi.Stated.Common"],
                   f"{a}.Proofs3": [f"{b}.Proofs5_2"], "OSR.Toolkit.Sine": [f"{a}.Stated2"],
                   f"{a}.Lemmas": [f"{a}.Stated"], "OSR.Rubi.C1.NoInstance": [f"{a}.Stated"],
                   "OSR.Toolkit.Witnesses.Sine": [f"{a}.Proofs2"]}
        self.assertEqual(check_mine.section_links(imports),
                         {(f"{a}.Proofs2", f"{b}.RuleLemmas"), (f"{a}.Proofs3", f"{b}.Proofs5_2"),
                          ("OSR.Toolkit.Sine", f"{a}.Stated2")})

    def test_proofs_that_the_export_does_not_find(self):
        sec = "OSR.Rubi.C8.S8_9"
        row = f"r14\t8.9\t{sec}.Stated\t{sec}.Proofs8\tOSR.R.rule14\tOSR.R.rule14_real OSR.R.rule14_complex"
        old = check_mine.theorems("namespace OSR.R\n\ntheorem rule14_real : x\n-- theorem rule14_complex\n")
        new = check_mine.theorems("namespace OSR.R\n@[simp] theorem rule14_complex :\n    x\nend OSR.R\n"
                                  "theorem OSR.R.rule15_real : x\nprivate theorem rule16_real : x\n")
        self.assertEqual((old, new), ({"OSR.R.rule14_real"}, {"OSR.R.rule14_complex", "OSR.R.rule15_real"}))
        proved = {f"{sec}.Proofs6": old, f"{sec}.Proofs8": new}
        apart = {f"{sec}.Proofs8": [f"{sec}.Stated"]}
        lost = [("OSR.R.rule14_real", f"{sec}.Proofs6", f"{sec}.Proofs8")]
        self.assertEqual(check_mine.out_of_reach(["# x", row], set(), proved, apart, set()), lost)
        # The row did not change: only the theorems of the changed modules count.
        self.assertEqual(check_mine.out_of_reach([row], {row}, proved, apart, {f"{sec}.Proofs8"}), [])
        self.assertEqual(check_mine.out_of_reach([row], {row}, proved, apart, {f"{sec}.Proofs6"}), lost)
        through = {f"{sec}.Proofs8": [f"{sec}.Proofs7"], f"{sec}.Proofs7": [f"{sec}.Proofs6"]}
        self.assertEqual(check_mine.out_of_reach([row], set(), proved, through, set()), [])
        # A module of another section does not pass the proof on.
        around = {f"{sec}.Proofs8": ["OSR.Toolkit.A"], "OSR.Toolkit.A": [f"{sec}.Proofs6"]}
        self.assertEqual(check_mine.out_of_reach([row], set(), proved, around, set()), lost)

    def test_row_without_its_theorems(self):
        rows = ["# id", "id\tsection\tstated_module\tproofs_module\trule_declaration\ttheorems",
                *("\t".join((i, "1.1", "S", "P", i, f"{i}_real {i}_complex {i}_fractional_real {i}_counterexample_complex"))
                  for i in ("a", "b", "c", "never"))]
        old = set(rows)
        before = {"a_real", "a_complex", "b_real", "b_complex", "c_complex"}
        lost = check_mine.no_longer_proved
        self.assertEqual(lost(rows, old, before, before), [])
        # b lost both, a has another theorem over ℝ, and c is refuted now over ℂ.
        now = {"a_fractional_real", "a_complex", "c_counterexample_complex"}
        self.assertEqual(lost(rows, old, now, before), [("b", "ℝ"), ("b", "ℂ")])
        # A variant that is removed with its row is no error.
        self.assertEqual(lost([r for r in rows if not r.startswith("b\t")], old, now, before), [])

    def test_removed_theorem_that_is_still_named(self):
        removed = {"OSR.Rubi.S1.a_real", "OSR.Rubi.S2.b_real"}
        texts = {
            "catalogue.lean": "import X\n\nopen OSR\nproofs := [``Rubi.S1.a_real]\n",
            "same.lean": "namespace OSR.Rubi.S2\ntheorem c : x := b_real\n",
            "opens.lean": "open OSR OSR.Rubi.S1 Filter\ntheorem c : x := (a_real).trans h\n",
            # Another theorem with that name, a longer name, and the name in another namespace.
            "other.lean": "namespace OSR.Rubi.S3\ntheorem a_real : x := y\ntheorem d : x := a_real\n",
            "both.lean": "namespace OSR.Rubi.S3\ntheorem a_real : x := y\nend OSR.Rubi.S3\n\nnamespace OSR.Rubi.S1\n"
                         "theorem d : x := a_real\nend OSR.Rubi.S1\n",
            "longer.lean": "namespace OSR.Rubi.S1\ntheorem d : x := a_real' (a_real_2) S1.a_realistic\n",
            "another.lean": "open OSR.Rubi.S1\ntheorem d : x := S9.a_real\n"}
        self.assertEqual(check_mine.still_named(removed, texts),
                         [("both.lean", 6, "OSR.Rubi.S1.a_real"), ("catalogue.lean", 4, "OSR.Rubi.S1.a_real"),
                          ("opens.lean", 2, "OSR.Rubi.S1.a_real"), ("same.lean", 2, "OSR.Rubi.S2.b_real")])

    def test_declared_names(self):
        text = ("namespace OSR.R.S1\ndef rule1 : CRule where\n  id := \"a\"\n\ndef b_nondegenerate : CRule := { b with\n"
                "  id := \"b\" }\n\ntheorem rule1_real : x := y\ndef c := 1\n")
        self.assertEqual(check_mine.declared(text), {f"OSR.R.S1.{n}" for n in ("rule1", "b_nondegenerate", "rule1_real")})

    def test_name_that_two_files_declare(self):
        one = ("@[expose] public section\nnoncomputable section\n\nnamespace OSR.A\n\nsection\ntheorem x : p := q\nend\n"
               "private theorem z : p := q\n@[simp] theorem y : p := q\nend OSR.A\ntheorem _root_.OSR.B.w : p := q\n")
        two = "namespace OSR\nnamespace A\nprotected def y := 1\ntheorem z : p := q\nend A\ndef y := 1\nend OSR\n"
        self.assertEqual(check_mine.declarations(one), {"OSR.A.x": 7, "OSR.A.y": 10, "OSR.B.w": 12})
        self.assertEqual(check_mine.declarations(two), {"OSR.A.y": 3, "OSR.A.z": 4, "OSR.y": 6})
        self.assertEqual(check_mine.declared_twice({"one": one, "two": two}, {"one"}), [("OSR.A.y", "one", 10, "two", 3)])
        self.assertEqual(check_mine.declared_twice({"one": one, "two": two}, set()), [])

    def test_parameters_that_a_new_condition_excludes(self):
        def rule(conditions, result='(.pow (.var "c") (.int (-1)))', name="rule1", key="rubi_1_r1"):
            return (f'def {name} : CRule where\n  id := "integration.{key}"; legacyId := none\n  shape := .antideriv\n'
                    f'  body := (.pow (.var "x") (.var "m"))\n  result := {result}\n  conditions := [{conditions}]\n')

        def lost(old, new, plain=frozenset()):
            found, few, done = parameters_kept.compare(parameters_kept.rules([old]), parameters_kept.rules([new]), plain)
            self.assertEqual((few, done), ([], 1))
            return [(r, refused) for r, _, refused in found]

        equation = '.eq (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.var "b") (.var "e"))'
        c, e = ('.ne (.var "c") (.int 0)', '.ne (.var "e") (.int 0)')
        # c = 0 has no value in the result, and e = 0 implies c = 0.
        self.assertEqual(lost(rule(equation), rule(f"{equation}, {c}")), [])
        self.assertEqual(lost(rule(equation), rule(f"{equation},\n    {e}")), [])
        self.assertEqual(len(lost(rule(equation, '(.var "c")'), rule(f"{equation}, {e}", '(.var "c")'))), 1)
        b = '.ne (.var "b") (.int 0)'
        self.assertEqual(lost(rule(c, '(.var "b")'), rule(f"{c}, {b}", '(.var "b")')),
                         [("rubi_1_r1", [[".ne", [".var", '"b"'], [".int", "0"]]])])
        # A variant may cover what the rule itself leaves out.
        variant = rule(c, '(.var "b")', "rule1_zero", "rubi_1_r1_zero")
        self.assertEqual(lost(rule(c, '(.var "b")'), rule(f"{c}, {b}", '(.var "b")') + "\n" + variant), [])
        # 0 ^ m has a value only in a statement with integer powers.
        power = '(.pow (.var "b") (.var "m"))'
        integer = f'.int (.var "m"), {c}'
        self.assertEqual(lost(rule(integer, power), rule(f"{integer}, {b}", power)), [])
        self.assertEqual(len(lost(rule(integer, power), rule(f"{integer}, {b}", power), {"rubi_1_r1"})), 1)

    def test_variants_of_a_changed_rule(self):
        rows = ["# x", *("\t".join((i, "1", "Stated", m, f"OSR.R.{d}", f"OSR.R.{d}_real"))
                         for i, m, d in (("r1", "P1", "a"), ("r1_nondegenerate", "P2", "a_n"), ("r1_x_y", "P3", "a_xy"),
                                         ("r12", "P4", "b"), ("r12_off_cut", "P5", "b_o"), ("r1_open", "P6", "a_o")))]
        proved = {f"P{k}": {f"OSR.R.{d}_real"} for k, d in enumerate(("a", "a_n", "a_xy", "b", "b_o"), 1)} | {"P6": set()}
        self.assertEqual(check_mine.variant_modules(rows, {"OSR.R.a"}, proved), {"P2", "P3"})
        self.assertEqual(check_mine.variant_modules(rows, {"OSR.R.a_n"}, proved), set())

    def test_modules_that_name_a_changed_rule(self):
        imports = {"S1.Stated": [], "S1.Proofs1": ["S1.Stated"], "S2.Proofs1": ["S1.Proofs1"], "S1.Proofs2": ["S1.Stated"],
                   "S3.Proofs1": []}
        texts = {
            "S1.Stated": "namespace OSR.R.S1\ndef rule1 : CRule where\n  id := \"a\"\n",
            "S1.Proofs1": "namespace OSR.R.S1\ntheorem rule1_real : x rule1 := y\n",
            # In another section's file, through another module; a longer name; not imported.
            "S2.Proofs1": "namespace OSR.R.S2\ntheorem old : x S1.rule1 := y\n",
            "S1.Proofs2": "namespace OSR.R.S1\ntheorem rule12_real : x rule12 rule1' := y\n",
            "S3.Proofs1": "open OSR.R.S1\ntheorem old : x rule1 := y\n"}
        self.assertEqual(check_mine.naming_modules({"OSR.R.S1.rule1"}, texts, imports), {"S1.Proofs1", "S2.Proofs1"})
        self.assertEqual(check_mine.naming_modules({"OSR.R.S1.rule2"}, texts, imports), set())

    def test_rows_to_check(self):
        rows = ["# x", *("\t".join((i, "1", "Stated", m, f"OSR.R.{i}", f"OSR.R.{i}_real OSR.R.{i}_complex"))
                         for i, m in (("a", "P1"), ("b", "P1"), ("c", "P2"), ("d", "P3")))]
        proved = {"P1": {"OSR.R.a_real"}, "P2": {"OSR.R.c_real"}, "P3": {"OSR.R.d_real"}}
        found = check_mine.rows_to_check(rows, {rows[1], rows[2], rows[4]}, proved, {"P1", "P2"})
        self.assertEqual([i for i, *_ in found], ["a", "c"])
        text = check_mine.row_check(found)
        self.assertIn("import P1\nimport P2\nimport Stated\n", text)
        self.assertIn('let ids := ["a", "c"]', text)
        for check in ("wellFormed", "recOk", "excludedOk", "offCutOk", "conditionsOk"):  # as the export
            self.assertIn(f"r.{check}, ", text)

    def test_theorem_lines(self):
        text = "theorem a : x\n@[simp] private lemma b : y\ndef c := 1\n-- theorem\nprotected theorem d : z\n"
        self.assertEqual(len(check_mine.THEOREM.findall(text)), 3)

    def test_changed_rules_without_an_instance(self):
        stated = ("namespace OSR.Rubi.S1\n\n/-- A. -/\ndef rule1 : CRule where\n  id := \"a\"\n\ndef rule2 : CRule where\n"
                  "  id := \"b\"\n\ndef rule3 : CRule where\n  id := \"c\"\n\nend OSR.Rubi.S1\n")
        new = stated.replace('"b"', '"x"').replace('def rule3 : CRule where\n  id := "c"\n\n', "")
        changed = check_mine.changed_rules(stated, new)
        self.assertEqual(changed, {"OSR.Rubi.S1.rule2", "OSR.Rubi.S1.rule3"})
        proofs = {"A": "namespace OSR.Rubi.S1\ntheorem rule2_no_real_instance : x\nend OSR.Rubi.S1\n",
                  "B": "namespace OSR.Rubi.S2\ntheorem rule2_no_real_instance : x\n"
                       "theorem OSR.Rubi.S1.rule3_no_complex_instance :\n    x\n",
                  "C": "namespace OSR.Rubi.S1\ntheorem rule1_no_real_instance : x\n"}
        self.assertEqual(check_mine.without_instance(proofs, changed),
                         {"A": ["OSR.Rubi.S1.rule2"], "B": ["OSR.Rubi.S1.rule3"]})


class ConditionRanges(unittest.TestCase):
    def test_comparison_has_two_sides(self):
        parse = state_rubi_rules.si.parse_full_form
        self.assertEqual(state_rubi_rules.two_sides(parse("LeQ[a, n]")), ["a", "n"])
        for t in ("LeQ[-2, n, 2]", "EqQ[a, b, c]", "GtQ[a]"):
            with self.assertRaisesRegex(ValueError, "a comparison has two"):
                state_rubi_rules.two_sides(parse(t))


if __name__ == "__main__":
    unittest.main()
