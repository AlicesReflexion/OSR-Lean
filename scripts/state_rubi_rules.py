#!/usr/bin/env python3
"""State the Rubi rules that have no statement yet as OSR v1 rule data.

Reads the vendored rule lists (`data/rubi-rules.tsv`, `data/rubi-release-rules.tsv`)
and an export directory written by `just export` (to know which rules already
have a record). A rule it can state is added, unproved, to its section:

* its declaration, `rule<n>` (`listRule<n>` for a rule only the converted list
  has), in a new module `OSR/Rubi/C<chapter>/S<section>/Stated.lean`, or
  `Stated2.lean` and so on where the section has one already (namespace
  `OSR.Rubi.S<section>`; `S<section>List` for a list section whose number the
  release uses for another section); a rule with core v2 constructs is followed
  by `<rule>.heads`;
* a new, empty proofs module for every 25 of the section's new rules;
* a row in `data/layout-v2.tsv`, which is how the exporter finds it, and
* its findings in `data/rule-notes.tsv`.

Nothing already in those files changes. A rule it cannot state is listed in
`data/not-migrated.tsv` with the reason and the missing symbol (status
"unsupported"). Proofs are never listed: they are found by name (AGENTS.md).

    python3 scripts/state_rubi_rules.py [EXPORT_DIR] [--write | --check] [--report]

A rule counts as stated when the export has a record for any locator of its
row (see scripts/status_inventory.py), or the layout has a row for it. `--check`
fails if `--write` would change a file; `--report` prints the counts per
category.

The translation follows the conventions of the existing transcriptions
(docs/integration.md, Encoding; the `v1_faithfulness.py` projection of
OpenSymbolicRules/Integration) and the additions documented in
docs/fork-changes.md ("Mechanically stated rules"):

* `Int[F, x] := G` becomes `int(λx. F) ⟶ λx. G`; residual `Int[H, x]` are
  holes, `Subst[Int[H, x], x, g]` a hole evaluated at `g`;
* n-ary `Add` and `Multiply` (and `Star`) are left-nested binary chains;
  `Sqrt[u]` is `root(u, 2)`, `E^u` is `exp(u)`, `Acot[u]` is `arctan(1/u)`,
  `Acoth[u]` is `arctanh(1/u)` (likewise `Asec`, `Acsc`, `Asech`, `Acsch`,
  which Mathematica defines as the inverse functions at `1/u`);
* optional wildcards are ordinary metavariables;
* `FreeQ` is the `independent` constraint; a metavariable with a numeric
  condition (which only numbers satisfy) is declared independent too;
* conditions are put in conjunctive normal form and mapped to `Cond`
  (`ne`, `eq`, `gt`, `ge`, `int`, `nint`, `rat`, `or`);
* Rubi's value-preserving helpers (`Simp`, `Dist`, `ExpandIntegrand`, …) are
  read as the value they compute, `With` constants are substituted, and
  `Rt[u, n]` is read as the principal root `u^(1/n)` (`root(u, 2)` for n = 2);
* tests that only order Rubi's choice between rules by the form of terms
  (`SimplerQ`, `LeafCount`, …) are heuristics: they are read as satisfied and
  recorded in a `heuristic:` finding.

Standard library only; output is deterministic for the same inputs.
"""

from __future__ import annotations

import argparse
import collections
import functools
import json
import pathlib
import re
import sys
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import rubi_readings
import rubi_shapes  # noqa: E402
import extra_conditions  # noqa: E402
import implied  # noqa: E402
import rule_notes  # noqa: E402
import status_inventory as si  # noqa: E402

RELEASE = "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"
GENERATOR = "scripts/state_rubi_rules.py"
# The statement families of OSRExport/Discovery.lean, as theorem name infixes.
STATEMENTS = ("", "fractional_", "v2_", "v2fractional_")
LAYOUT = ROOT / "data" / "layout-v2.tsv"
NOT_MIGRATED = ROOT / "data" / "not-migrated.tsv"
PRIORITY_BASE = 200000
MAX_CLAUSES = 16  # a longer normal form is reduced first (`reduced`)
MAX_REDUCED = 48


class Unsupported(Exception):
    """The rule cannot be stated: `what` names the missing symbol or construct."""

    def __init__(self, what: str, detail: str = ""):
        super().__init__(what)
        self.what = what
        self.detail = detail


# ------------------------------------------------------------------ terms

OP1 = {
    "Sin": "sin", "Cos": "cos", "Tan": "tan", "Cot": "cot", "Sec": "sec", "Csc": "csc",
    "sin": "sin", "cos": "cos", "tan": "tan", "cot": "cot", "sec": "sec", "csc": "csc",
    "Sinh": "sinh", "Cosh": "cosh", "Tanh": "tanh", "Coth": "coth", "Sech": "sech", "Csch": "csch",
    "Asin": "arcsin", "Acos": "arccos", "Atan": "arctan", "Asinh": "arcsinh", "Acosh": "arccosh",
    "Atanh": "arctanh", "Log": "ln", "Exp": "exp", "Abs": "abs",
}
# Inverse functions Mathematica defines at the reciprocal: ArcCot[z] = ArcTan[1/z], …
RECIPROCAL_INVERSE = {"Acot": "arctan", "Acoth": "arctanh", "Asec": "arccos", "Acsc": "arcsin",
                      "Asech": "arccosh", "Acsch": "arcsinh"}
# Rubi helpers whose value is their (first) argument.
IDENTITY_HELPERS = {"Simp", "Simplify", "FullSimplify", "Together", "Cancel", "Expand",
                    "SimplifyIntegrand", "ExpandToSum", "ExpandIntegrand", "ExpandExpression",
                    "NormalizeIntegrand"}
# Of these, the ones whose second argument is the variable (or absent).
SPECIAL_FUNCTIONS = {
    "Erf", "Erfc", "Erfi", "FresnelS", "FresnelC", "SinIntegral", "CosIntegral", "SinhIntegral",
    "CoshIntegral", "ExpIntegralEi", "ExpIntegralE", "LogIntegral", "PolyLog", "Gamma", "LogGamma",
    "PolyGamma", "Zeta", "EllipticF", "EllipticE", "EllipticPi", "Hypergeometric2F1",
    "HypergeometricPFQ", "AppellF1", "ProductLog", "Atan2", "BesselJ", "EulerGamma", "Binomial",
    "Factorial",
}
HEURISTIC = {"SimplerQ", "SumSimplerQ", "SimplerSqrtQ", "NiceSqrtQ", "SimplerIntegrandQ"}
# Second batch: form tests that only ask whether a term is already written in a normal form
# (LinearMatchQ[u, x]: u matches a + b x syntactically); Rubi uses them to rewrite a term into
# that form, which leaves its value unchanged.
FORM_TESTS = {"LinearMatchQ", "QuadraticMatchQ"}
# Second batch: tests that a wildcard is a polynomial of a fixed degree in x, and the degree.
POLY_TESTS = {"LinearQ": 1, "QuadraticQ": 2}
# Second batch: Rubi's user options, which choose between equivalent forms of a result.
OPTIONS = {"$UseGamma"}
# Constructs left unsupported, and why (the reason in data/not-migrated.tsv).
# Rules that match any integrand (u_) and hand it to one of Rubi's programs, which returns the same
# function written differently: they say nothing about particular functions, so there is no claim to
# prove.  Program -> what it does.
PROGRAMS = {
    "IntSum": "integrates a sum term by term",
    "DeactivateTrig": "renames sin, cos, and the other trigonometric functions to Rubi's inert copies "
                      "of them",
    "TrigSimplify": "simplifies a trigonometric expression",
    "NormalizeIntegrand": "writes an expression in Rubi's normal form",
}
UNSUPPORTED_WHY = {
    "PolynomialQ": "PolynomialQ[u, x] lets u stand for a polynomial of any degree in x, which a v1 "
                   "metavariable (a value, not a function of x) cannot represent",
    "PolyQ": "PolyQ[u, x] lets u stand for a polynomial of any degree in x, which a v1 metavariable "
             "(a value, not a function of x) cannot represent",
    "Not[RationalQ]": "an irrationality condition (Not[RationalQ]); v1 has no condition for it, and "
                      "adding one changes the core condition type",
    "Denominator": "Denominator[m] is the least k > 0 with k m an integer; v1 conditions cannot "
                   "express that minimality (coprimality)",
    "FracPart": "FracPart[u] is the sum of the non-integer terms of u, which depends on how u is "
                "written, not only on its value",
    "IntPart": "IntPart[u] is the sum of the integer terms of u, which depends on how u is written, "
               "not only on its value",
    "HypergeometricPFQ": "uses HypergeometricPFQ with more upper than lower parameters, which has a cut "
                         "from z = 1 and no semantics in OSR except for the parameters 1, s, s; s + 1/2, s + 1",
    "PiecewiseLinearQ": "PiecewiseLinearQ[u, x] says that the derivative of u is constant between "
                        "jumps, which the rule needs and OSR has no condition for",
}

# ---- core v2 (docs/core-v2.md)
# Head symbols: (HeadSem constant, its module, the domains it has a meaning in).
HEADS = {
    "rubi1#PolyQ": ("OSR.Heads.polyQ", "OSR.Heads.Polynomial", ("real", "complex")),
    "rubi1#PolynomialQuotient": ("OSR.Heads.polynomialQuotient", "OSR.Heads.Polynomial", ("real", "complex")),
    "rubi1#PolynomialRemainder": ("OSR.Heads.polynomialRemainder", "OSR.Heads.Polynomial", ("real", "complex")),
    "rubi1#Coeff": ("OSR.Heads.coefficient", "OSR.Heads.Polynomial", ("real", "complex")),
    "rubi1#Expon": ("OSR.Heads.exponent", "OSR.Heads.Polynomial", ("real", "complex")),
    "osr1#identity": ("OSR.Heads.identity", "OSR.Heads.Identity", ("real", "complex")),
    "osr1#constant": ("OSR.Heads.constant", "OSR.Heads.Identity", ("real", "complex")),
    "rubi1#Denominator": ("OSR.Heads.denominator", "OSR.Heads.Rational", ("real", "complex")),
    "rubi1#Numerator": ("OSR.Heads.numerator", "OSR.Heads.Rational", ("real", "complex")),
    "nums1#i": ("OSR.Heads.imaginaryUnit", "OSR.Heads.ImaginaryUnit", ("complex",)),
    "hypergeo0#gamma": ("OSR.Heads.gamma", "OSR.Heads.Gamma", ("real", "complex")),
    "rubi1#Erf": ("OSR.Heads.erf", "OSR.Heads.Erf", ("real", "complex")),
    "rubi1#Erfc": ("OSR.Heads.erfc", "OSR.Heads.Erfc", ("real", "complex")),
    "rubi1#Erfi": ("OSR.Heads.erfi", "OSR.Heads.Erfi", ("real", "complex")),
    "rubi1#FresnelS": ("OSR.Heads.fresnelS", "OSR.Heads.FresnelS", ("real", "complex")),
    "rubi1#FresnelC": ("OSR.Heads.fresnelC", "OSR.Heads.FresnelC", ("real", "complex")),
    "rubi1#ProductLog": ("OSR.Heads.productLog", "OSR.Heads.ProductLog", ("real", "complex")),
    "rubi1#PolyLog": ("OSR.Heads.polyLog", "OSR.Heads.PolyLog", ("real", "complex")),
    "rubi1#EllipticF": ("OSR.Heads.ellipticF", "OSR.Heads.EllipticF", ("real", "complex")),
    "rubi1#EllipticE": ("OSR.Heads.ellipticE", "OSR.Heads.EllipticE", ("real", "complex")),
    "rubi1#EllipticPi": ("OSR.Heads.ellipticPi", "OSR.Heads.EllipticPi", ("real", "complex")),
    "rubi1#SinIntegral": ("OSR.Heads.sinIntegral", "OSR.Heads.SinIntegral", ("real", "complex")),
    "rubi1#CosIntegral": ("OSR.Heads.cosIntegral", "OSR.Heads.CosIntegral", ("real", "complex")),
    "rubi1#SinhIntegral": ("OSR.Heads.sinhIntegral", "OSR.Heads.SinhIntegral", ("real", "complex")),
    "rubi1#CoshIntegral": ("OSR.Heads.coshIntegral", "OSR.Heads.CoshIntegral", ("real", "complex")),
    "rubi1#ExpIntegralEi": ("OSR.Heads.expIntegralEi", "OSR.Heads.ExpIntegralEi", ("real", "complex")),
    "rubi1#LogIntegral": ("OSR.Heads.logIntegral", "OSR.Heads.LogIntegral", ("real", "complex")),
    "rubi1#Gamma": ("OSR.Heads.incompleteGamma", "OSR.Heads.IncompleteGamma", ("real", "complex")),
    "rubi1#ExpIntegralE": ("OSR.Heads.expIntegralE", "OSR.Heads.ExpIntegralE", ("real", "complex")),
    "rubi1#LogGamma": ("OSR.Heads.logGamma", "OSR.Heads.LogGamma", ("real", "complex")),
    "rubi1#PolyGamma": ("OSR.Heads.polyGamma", "OSR.Heads.PolyGamma", ("real", "complex")),
    "rubi1#Atan2": ("OSR.Heads.atan2", "OSR.Heads.Atan2", ("real", "complex")),
    "rubi1#Zeta": ("OSR.Heads.zeta", "OSR.Heads.Zeta", ("real", "complex")),
    "rubi1#BesselJ": ("OSR.Heads.besselJ", "OSR.Heads.BesselJ", ("real", "complex")),
    "rubi1#HypergeometricPFQ": ("OSR.Heads.hypergeometricPFQ", "OSR.Heads.HypergeometricPFQ",
                                ("real", "complex")),
    "rubi1#Hypergeometric2F1": ("OSR.Heads.hypergeometric2F1", "OSR.Heads.Hypergeometric2F1",
                                ("real", "complex")),
    "rubi1#AppellF1": ("OSR.Heads.appellF1", "OSR.Heads.AppellF1", ("real", "complex")),
    "nums1#gamma": ("OSR.Heads.eulerGamma", "OSR.Heads.EulerGamma", ("real", "complex")),
    "calculus1#diff": ("OSR.Heads.derivative", "OSR.Heads.Derivative", ("real", "complex")),
}
HEADS.update(rubi_shapes.HEADS)
HEADS.update(rubi_readings.HEADS)
# Conditions that a rule leaves to an earlier one, which takes the other instances:
# legacy id -> (condition, earlier rule, the instances it takes, the condition in words).
EARLIER_RULES = {
    "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:12": (
        "NeQ[Add[a, b], 0]", "4.1.7 #7", "a + b = 0", "a + b ≠ 0"),
}
# Instances that a rule's pattern never sees, because Mathematica evaluates the integrand first:
# legacy id -> (condition, the evaluation, the condition in words).
EVALUATED_FIRST = {
    "rubi:8 Special functions/8.10 Bessel functions:3": (
        "Or[Not[IntegerQ[n]], GeQ[n, 0]]",
        "Mathematica evaluates BesselJ[-1, x] to -BesselJ[1, x], BesselJ[-2, x] to BesselJ[2, x], and "
        "so on, so RUBI's pattern never matches a negative integer n",
        "n ∉ ℤ or n ≥ 0"),
    "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:16": (
        "EqQ[b, 1]",
        "Mathematica evaluates (b Tan[u])^n to b^n Tan[u]^n for every integer n, and RUBI requires an "
        "odd n and takes the constant b^n out, so its pattern only ever matches b = 1; its result "
        "has no factor b^n and would be wrong for other b",
        "b = 1"),
}
# Rules that hold off a branch cut (`CRule.offCutReal`, `CRule.offCutComplex`): legacy id -> the
# expressions (FullForm) that must be positive over R, those that must be off the negative real axis
# and 0 over C, and why.  Over C no open region may be left out, over R some interval must remain
# (`CRule.HoldsFX`).
_CXN = "Multiply[c, Power[x, n]]"
_CDX = "Add[c, Multiply[d, x]]"
_ABX = "Add[a, Multiply[b, x]]"
_LOG_ARGUMENT = f"Multiply[e, Power[Multiply[f, Power[{_ABX}, p], Power[{_CDX}, q]], r]]"
_QUADRATIC_RATIO = ("Multiply[c, Add[a, Multiply[b, Power[x, 2]]], Power[Multiply[a, "
                    "Add[c, Multiply[d, Power[x, 2]]]], -1]]")
_LN_CUT = ("the integrand has a value where the argument of its logarithm is a negative real number, "
           "but the principal logarithm is not continuous there, so the result has no derivative.")
_LN_X = ("the result contains ln(x), which has no value over R for x < 0 and is not continuous over C "
         "on the negative real axis, although the integrand has a value there.")
_LN_X_ONLY = ("the result contains ln(x), which is not continuous over C on the negative real axis.  For b > 0 the "
              "integrand has the same cut, and for other b it has a value there.")
_JUMPS = (" The result jumps there (checked numerically at 12 random points of each cut, not proved in "
          "Lean), so the exclusion is necessary for general parameters.")
_NO_VALUE = (" There the new integral has no value by the definition of arctanh, so the exclusion is "
             "necessary.")
_LN_X_ZERO = _JUMPS + (" For a = 0 the logarithm drops out and over C nothing need be left out: see the variant "
              "zero_constant.  For a != 0 the result jumps by 2 pi i a on the whole cut, for all b and "
              "c, since its other terms are analytic there (an argument by hand, not proved in Lean); by it the "
              "two together give the exact range.")
_JUMPS_U = (" The condition on u has two solutions, and they are treated differently on the cut: for one of them the "
            "arctanh in the integrand has no value there, so nothing more is left out; for the other the "
            "result jumps (both checked numerically at 12 random points, not proved in Lean), so the "
            "exclusion is necessary.")
_ARCTAN_CUT = ("arctan(z) has a value where 1 + z^2 is a negative real number, but it is not continuous there, "
               "and the integrand has a value there.")
_ARCTAN_LN_CUT = ("arctan(z) has a value where 1 + z^2 is a negative real number, and ln(z) where z is a negative "
                  "real number, but they are not continuous there, and the integrand has a value there.")
_JUMPS_ARCTAN = (" The result jumps there (checked numerically at 12 random points for each solution u of the "
                 "condition on u, not proved in Lean), so the exclusion is necessary for general parameters.")
_JUMPS_ARCTAN_U = (" The condition on u has two solutions. The result jumps on the cut of the arctangent for both, "
                   "and on the cut of ln(u) for one of them; for the other one the arctangent is on its cut "
                   "there too (checked numerically at 12 random points each, not proved in Lean). So the exclusion "
                   "is necessary for general parameters.")
_JUMPS_BY_PI = (" The arctangent, and with it the integrand, jumps there, so for general parameters no function has the "
                "integrand as its derivative there, and the exclusion is necessary (an argument by hand, not proved "
                "in Lean).")
_LN_OF_INVERSE = ("the result contains ln({0}), which is not continuous over C where {0} is a negative real number, "
                  "although the integrand has a value there.")
_LN_JUMP = (" The logarithm in the result jumps by 2 pi i there (an argument by hand, not proved in Lean), so the "
            "exclusion is necessary for general parameters.")
_CX, _CX_INVERSE = "Multiply[c, x]", "Power[Multiply[c, x], -1]"
_CXN = "Multiply[c, Power[x, n]]"
_W1 = "Multiply[2, Power[Add[1, Multiply[-1, ImaginaryI, c, x]], -1]]"
_W2 = ("Multiply[2, c, Add[d, Multiply[e, x]], Power[Multiply[Add[Multiply[c, d], Multiply[ImaginaryI, e]], "
       "Add[1, Multiply[-1, ImaginaryI, c, x]]], -1]]")
_ARCTAN_RESULT = ("arctan(z) has a value where 1 + z^2 is a negative real number, and the logarithms in the result "
                  "where their arguments are negative real numbers, but they are not continuous there, and the "
                  "integrand has a value there.")
_JUMPS_RATIO = (" The result jumps there (checked numerically at 24 random points, not proved in Lean), so the "
                "exclusion is necessary for general parameters.")
_RATIO_SEGMENT = ("The arctanh(y) and PolyLog[2, y] in the result have no value where y is a real number of at least 1; "
                  "the integrand has a value there. ")
_JUMPS_SEGMENT = ("For a = 0 the values of the result on the two sides agree there, otherwise they differ (both "
                  "checked numerically at 12 random points, not proved in Lean).")
_ROOT_SEGMENT = (" The other expression, 1 + (c x)^2, leaves out nothing: where it is a negative real number or 0, "
                 "the root in the integrand has no value or is 0.")
_REAL_SEGMENT = (" Over ℝ the integrand itself needs |c x| < 1 and x to be nonzero, and y is at least 1 where c x < 0, so "
                 "c x > 0 is exactly the range where both the integrand and the result have values.")
_INTEGRAND_JUMPS = (" The integrand itself jumps there (checked numerically at 12 random points of each cut, not proved in "
                    "Lean). Over ℂ, a function that is not continuous at a point has no antiderivative near it (proved in "
                    "Lean: no_antiderivative_of_not_continuousAt in OSR/Toolkit/JumpNoAntiderivative.lean), so no formula "
                    "can hold near such a point: for general parameters the range is exact.")
_LN_BODY = ("ln(z) has a value where z is a negative real number, but it is not continuous there, and the integrand "
            "contains such a logarithm.")
_ARCTAN_BODY = ("arctan(z) has a value where 1 + z^2 is a negative real number, but it is not continuous there, and the "
                "integrand contains such an arctangent.")
_ARCTAN_AS_LOGS = ("the rule writes arctan(z) as (i/2) ln(1 - i z) - (i/2) ln(1 + i z). Where 1 - i z is a negative real number, that is "
                   "z = -i y with y > 1, the principal arctangent used here differs from this by pi, and the integrand has a value there.")
_ARCTAN_AS_LOGS_NOTE = (" The other half of the cut of the arctangent is not left out, since the formula holds there. With RUBI's own "
                        "arctangent, which has the other value on this half line, the two sides are equal there too.")
_LN_ARCTAN_BODY = ("ln(z) has a value where z is a negative real number, and arctan(z) where 1 + z^2 is one, but they are not "
                   "continuous there, and the integrand contains both.")
_3_1, _3_3, _3_4 = ("3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p", "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p",
                    "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p")
_7_3 = "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/"
_3_2 = "3 Logarithms/3.2"
_3_2_2 = f"{_3_2}.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p"
_3_2_1, _3_2_3 = (f"{_3_2}.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p",
                  f"{_3_2}.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s")
_LN_RATIO = "Multiply[e, Power[Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]], n]]"
_LN_PRODUCT = ("Multiply[e, Power[Multiply[f, Power[Add[a, Multiply[b, x]], p], "
               "Power[Add[c, Multiply[d, x]], q]], r]]")
_LN_LINEAR = "Multiply[c, Power[Add[d, Multiply[e, x]], n]]"
_LN_LINEAR_2 = "Multiply[h, Power[Add[i, Multiply[j, x]], m]]"
_LN_LINEAR_3 = "Multiply[h, Power[Add[f, Multiply[g, x]], m]]"
_LN_BINOMIAL = "Multiply[c, Power[Add[d, Multiply[e, Power[x, n]]], p]]"
_LN_SQUARE = "Add[f, Multiply[g, Power[x, 2]]]"
# Reduction formulas and other rules whose integrand has the cut: the arguments of its logarithms -> the rules.
_LN_BODIES = [
    ([_CXN], ["rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:3",
              *(f"rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:{n}" for n in (1, 3, 4, 5, 6)),
              *(f"rubi:{_3_1}:{n}" for n in (2, 5, 10, 11, 12, 13, 22)), f"rubi@{RELEASE}:{_3_1}.m:7",
              *(f"rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:{n}" for n in (3, 6, 8, 9)),
              *(f"rubi:3 Logarithms/3.5 Miscellaneous logarithms:{n}" for n in (16, 21, 23)),
              f"rubi@{RELEASE}:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:8",
              *(f"rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:{n}" for n in (1, 5, 6, 7, 9, 10))]),
    ([_CXN, "Multiply[f, Power[x, r]]"], ["rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:28"]),
    (["Multiply[d, Power[Add[e, Multiply[f, Power[x, m]]], r]]", _CXN],
     ["rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:33"]),
    ([_LN_LINEAR], [*(f"rubi:{_3_3}:{n}" for n in (7, 10, 12, 22, 34, 39)), f"rubi@{RELEASE}:{_3_3}.m:44"]),
    (["Multiply[f, Power[x, m]]", _LN_LINEAR], [*(f"rubi:{_3_3}:{n}" for n in (27, 31)), f"rubi@{RELEASE}:{_3_3}.m:34"]),
    ([_LN_LINEAR, "Multiply[f, Power[x, m]]"], [f"rubi:{_3_3}:{n}" for n in (29, 30)]),
    (["Multiply[c, Power[Add[d, Multiply[e, Power[x, -1]]], p]]"], [f"rubi:{_3_4}:2"]),
    ([_LN_LINEAR, _LN_LINEAR_2], [f"rubi:{_3_3}:35", *(f"rubi@{RELEASE}:{_3_3}.m:{n}" for n in (45, 55))]),
    ([_LN_BINOMIAL], [*(f"rubi:{_3_4}:{n}" for n in (1, 3, 7, 9, 14)),
                      *(f"rubi@{RELEASE}:{_3_4}.m:{n}" for n in (2, 4, 12))]),
    ([_LN_BINOMIAL, "Multiply[f, Power[x, q]]"], [f"rubi:{_3_4}:27"]),
    ([_LN_RATIO], [f"rubi:{_3_2_1}:{n}" for n in (1, 13)]),
    (["Multiply[e, Power[Add[a, Multiply[b, x]], n], Power[Add[c, Multiply[d, x]], mn]]"],
     [f"rubi:{_3_2_1}:{n}" for n in (2, 14)]),
    ([_LN_PRODUCT], [f"rubi:{_3_2_3}:{n}" for n in (2, 4, 7)]),
    ([_LN_PRODUCT, "Multiply[i, Power[Add[g, Multiply[h, x]], n]]"], [f"rubi:{_3_2_3}:8"]),
    ([_LN_PRODUCT, "Multiply[i, Power[Multiply[j, Power[Add[g, Multiply[h, x]], t]], u]]"], [f"rubi:{_3_2_3}:18"]),
    (["Multiply[c, Power[Log[Multiply[d, Power[x, n]]], p]]", "Multiply[d, Power[x, n]]"],
     [*(f"rubi:3 Logarithms/3.5 Miscellaneous logarithms:{n}" for n in (1, 3)),
      f"rubi@{RELEASE}:3 Logarithms/3.5 Miscellaneous logarithms.m:3"]),
    ([f"Add[a, Multiply[b, Power[Power[F, Multiply[e, {_CDX}]], n]]]"],
     [f"rubi@{RELEASE}:2 Exponentials/2.3 Miscellaneous exponentials.m:95"]),
    (["Multiply[d, x]"], [f"rubi:2 Exponentials/2.3 Miscellaneous exponentials:{n}" for n in (6, 7)]
     + [f"rubi@{RELEASE}:2 Exponentials/2.3 Miscellaneous exponentials.m:{n}" for n in (7, 8)]),
    ([_LN_LINEAR], [f"rubi:2 Exponentials/2.3 Miscellaneous exponentials:{n}" for n in (69, 70, 73, 75)]),
    (["Multiply[b, x]"], [f"rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:{n}"
                          for n in (47, 48, 49, 50)]),
    ([_CXN], [f"rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:{n}"
              for n in (1, 2, 5, 6, 11, 12, 13, 14, 15, 16, 21, 22, 29, 30, 33, 34, 39, 40, 45, 46)]),
    (["x"], [f"rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:{n}"
             for n in (7, 8, 17, 18, 35, 36, 41, 42)]),
    ([_LN_LINEAR_3], [
        *(f"rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:{n}" for n in (29, 30)),
        f"rubi@{RELEASE}:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:41",
        "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:15",
        f"rubi@{RELEASE}:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n.m:21",
        "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n:17"]),
    (["Add[f, Multiply[g, x]]"], [f"rubi:{_7_3}7.3.1 u (a+b arctanh(c x^n))^p:135",
                                  f"rubi:{_7_3}7.3.4 u (a+b arctanh(c x))^p:115",
                                  f"rubi@{RELEASE}:{_7_3}7.3.4 u (a+b arctanh(c x))^p.m:127"]),
    ([_CXN], [
        *(f"rubi@{RELEASE}:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m:{n}" for n in (19,)),
        *(f"rubi@{RELEASE}:{_3_1}.m:{n}" for n in (3, 16, 24, 26)),
        *(f"rubi@{RELEASE}:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:{n}" for n in (3, 59, 60)),
        *(f"rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:{n}" for n in (17, 18, 19, 20)),
        *(f"rubi:{_3_1}:{n}" for n in (3, 23, 24, 25, 26, 27)),
        *(f"rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:{n}" for n in (42, 43, 58, 59)),
    ]),
    ([_CXN, "Multiply[f, Power[x, r]]"], [
        *(f"rubi@{RELEASE}:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:{n}" for n in (33, 38)),
        *(f"rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:{n}" for n in (50, 51)),
    ]),
    (["Multiply[d, Power[Add[e, Multiply[f, Power[x, m]]], r]]", _CXN], [
        *(f"rubi@{RELEASE}:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:{n}" for n in (42, 43, 48, 50)),
        *(f"rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:{n}" for n in (53, 54, 55, 57)),
    ]),
    (["Multiply[d, Add[e, Multiply[f, Power[x, m]]]]", _CXN], [
        *(f"rubi@{RELEASE}:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:{n}" for n in (49,)),
        *(f"rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:{n}" for n in (56,)),
    ]),
    ([_LN_LINEAR], [
        *(f"rubi@{RELEASE}:{_3_3}.m:{n}" for n in (26, 59)),
        *(f"rubi:{_3_3}:{n}" for n in (52, 55, 61)),
        "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:1",
    ]),
    ([_LN_RATIO], ["rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:1"]),
    (["Multiply[f, Power[x, m]]", _LN_LINEAR], [
        *(f"rubi@{RELEASE}:{_3_3}.m:{n}" for n in (35, 40)),
        *(f"rubi:{_3_3}:{n}" for n in (59, 60)),
    ]),
    ([_LN_BINOMIAL], [
        *(f"rubi@{RELEASE}:{_3_4}.m:{n}" for n in (38,)),
        *(f"rubi:{_3_4}:{n}" for n in (34, 39)),
    ]),
    ([_LN_SQUARE], [
        *(f"rubi@{RELEASE}:{_7_3}7.3.4 u (a+b arctanh(c x))^p.m:{n}" for n in (158, 159)),
        *(f"rubi:{_7_3}7.3.4 u (a+b arctanh(c x))^p:{n}" for n in (160, 161)),
    ]),
]
_513 = "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n"
_5_3 = "5 Inverse trig functions/5.3 Inverse tangent/"
_532 = f"{_5_3}5.3.2 (d x)^m (a+b arctan(c x^n))^p"
_533, _534 = f"{_5_3}5.3.3 (d+e x)^m (a+b arctan(c x^n))^p", f"{_5_3}5.3.4 u (a+b arctan(c x))^p"
_537 = f"{_5_3}5.3.7 Miscellaneous inverse tangent"
_F_POWER = "Power[f, Add[c, Multiply[d, x]]]"
_SQUARE = "Add[1, Power[Multiply[c, x], 2]]"
_OVER_ROOT = "Multiply[c, x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]]"
_SQUARE_INVERSE = "Add[1, Power[Power[Multiply[c, x], -1], 2]]"
# The same for arctangents: 1 + z^2 for their arguments z -> the rules.
_ARCTAN_BODIES = [
    ([_SQUARE], [*(f"rubi:{_533}:{n}" for n in (9, 11)),
                 *(f"rubi:{_534}:{n}" for n in (9, 11, 15, 23, 27, 29, 31, 33, 47, 51, 55, 59, 61, 63, 65, 67, 69, 71,
                                                73, 75, 97, 103, 154)),
                 *(f"rubi@{RELEASE}:{_534}.m:{n}" for n in (39, 63, 79, 83, 105, 113))]),
    ([_SQUARE_INVERSE], [*(f"rubi:{_533}:{n}" for n in (10, 12)),
                         *(f"rubi:{_534}:{n}" for n in (16, 24, 34, 46, 48, 52, 56, 60, 62, 66, 72, 74, 76, 98, 104, 155)),
                         f"rubi@{RELEASE}:{_534}.m:114"]),
    (["Add[1, Power[Power[Multiply[a, x], -1], 2]]"], [f"rubi:{_5_3}5.3.6 Exponentials of inverse tangent:{n}"
                                                             for n in (*range(42, 45), 46, 50, 51, 53, 55, *range(56, 62), *range(65, 69))]),
    (["Add[1, Power[Multiply[a, x], 2]]"], [f"rubi:{_5_3}5.3.6 Exponentials of inverse tangent:{n}"
                                                for n in (*range(1, 7), *range(11, 16), *range(19, 25), 28)]),
    (["Add[1, Power[Multiply[c, Add[a, Multiply[b, x]]], 2]]"], [f"rubi:{_5_3}5.3.6 Exponentials of inverse tangent:{n}"
                                                                for n in (35, 36, 37)]),
    (["Add[1, Power[Add[a, Multiply[b, x]], 2]]"], [f"rubi:{_5_3}5.3.6 Exponentials of inverse tangent:38"]),
    *(([f"Add[1, Power[{f}[{_ABX}], 2]]"], [f"rubi:{_5_3}5.3.7 Miscellaneous inverse tangent:{n}"])
      for f, n in (("Tanh", 47), ("Coth", 49))),
    ([f"Add[1, Power[{_ABX}, 2]]"], [f"rubi:{_5_3}5.3.7 Miscellaneous inverse tangent:74"]),
    ([f"Add[1, Power[Power[{_ABX}, -1], 2]]"], [f"rubi:{_5_3}5.3.7 Miscellaneous inverse tangent:75"]),
    (["Add[1, Power[Add[c, Multiply[d, x]], 2]]"], [f"rubi:{_5_3}5.3.5 u (a+b arctan(c+d x))^p:7"]),
    (["Add[1, Power[Power[Add[c, Multiply[d, x]], -1], 2]]"], [f"rubi:{_5_3}5.3.5 u (a+b arctan(c+d x))^p:8"]),
    ([_SQUARE_INVERSE, _SQUARE], [f"rubi:{_534}:126"]),
    ([_SQUARE, _SQUARE_INVERSE], [f"rubi:{_534}:127"]),
    (["Add[1, Power[Multiply[c, Power[x, n]], 2]]"], [f"rubi:{_532}:5", f"rubi:{_532}:15", f"rubi:{_533}:15",
                                                         f"rubi@{RELEASE}:{_533}.m:17"]),
    (["Add[1, Power[Power[Multiply[c, Power[x, n]], -1], 2]]"], [f"rubi:{_532}:6", f"rubi:{_532}:16", f"rubi:{_533}:16"]),
    ([_SQUARE], [
        *(f"rubi@{RELEASE}:{_534}.m:{n}" for n in (7, 49, 89)),
        *(f"rubi:{_534}:{n}" for n in (5, 7, 43, 57, 79, 89, 91, 95, 109, 148, 152)),
    ]),
    ([_SQUARE_INVERSE], [
        *(f"rubi@{RELEASE}:{_534}.m:{n}" for n in (8, 14, 16, 34, 50, 72, 76, 78, 90, 98, 100, 102, 104)),
        *(f"rubi:{_534}:{n}" for n in (8, 26, 30, 32, 44, 58, 80, 110, 149, 153)),
    ]),
    ([f"Add[1, Power[{_OVER_ROOT}, 2]]"], [f"rubi@{RELEASE}:{_537}.m:17", f"rubi:{_537}:21", f"rubi:{_537}:23"]),
    ([f"Add[1, Power[Power[{_OVER_ROOT}, -1], 2]]"],
     [f"rubi:{_537}:18", f"rubi@{RELEASE}:{_537}.m:22", f"rubi@{RELEASE}:{_537}.m:24"]),
    ([_SQUARE], [*(f"rubi:{_534}:{n}" for n in (49, 53, 150)), *(f"rubi@{RELEASE}:{_534}.m:{n}" for n in (9, 41))]),
    ([_SQUARE_INVERSE], [*(f"rubi:{_534}:{n}" for n in (20, 38, 50, 54, 86, 151)),
                         *(f"rubi@{RELEASE}:{_534}.m:{n}" for n in (10, 43))]),
    ([f"Add[1, Power[{_OVER_ROOT}, 2]]"], [f"rubi:{_537}:13"]),
    ([f"Add[1, Power[Power[{_OVER_ROOT}, -1], 2]]"], [f"rubi@{RELEASE}:{_537}.m:14"]),
    (["Add[1, Power[Add[a, Multiply[b, Power[x, n]]], 2]]"], [f"rubi:{_537}:1", f"rubi:{_537}:5"]),
    (["Add[1, Power[Power[Add[a, Multiply[b, Power[x, n]]], -1], 2]]"], [f"rubi@{RELEASE}:{_537}.m:2", f"rubi:{_537}:6"]),
    *(([f"Add[1, Power[{f}[{_ABX}], 2]]"], [f"rubi:{_537}:{n}"]) for f, n in (("Tanh", 43), ("Coth", 45))),
    *(([f"Add[1, Power[Power[{f}[{_ABX}], -1], 2]]"], [f"rubi@{RELEASE}:{_537}.m:{n}" for n in ns])
      for f, ns in (("Tanh", (46, 50)), ("Coth", (48, 52)))),
    *(([f"Add[1, Power[Add[c, Multiply[d, {f}[{_ABX}]]], 2]]"], [f"rubi:{_537}:{n}" for n in ns])
      for f, ns in (("Tan", (27, 31, 35, 39)), ("Cot", (29, 33, 37, 41)), ("Tanh", (51, 55, 59, 63)), ("Coth", (53, 57, 61, 65)))),
    *(([f"Add[1, Power[Power[Add[c, Multiply[d, {f}[{_ABX}]]], -1], 2]]"], [f"rubi:{_537}:{n}" for n in ns])
      for f, ns in (("Tan", (28, 32, 36, 40)), ("Cot", (30, 34, 38, 42)), ("Tanh", (52, 56, 60, 64)), ("Coth", (54, 58, 62, 66)))),
]
# Both a logarithm and an arctangent.
_CONJUGATE_BODY = ("the new integral has powers of two factors with the product {}, and one of them is a negative real number "
                   "where that product is one. The powers have no value there, unless the exponents are integers, although "
                   "the integrand can have one there.")
_LN_ARCTAN_BODIES = [
    ([_LN_SQUARE, _SQUARE], [f"rubi:{_534}:144"]),
    ([_LN_SQUARE, _SQUARE], [
        *(f"rubi@{RELEASE}:{_534}.m:{n}" for n in (156, 158)),
        *(f"rubi:{_534}:{n}" for n in (158, 160)),
    ]),
    ([_LN_SQUARE, _SQUARE_INVERSE], [
        *(f"rubi@{RELEASE}:{_534}.m:{n}" for n in (157, 159)),
        *(f"rubi:{_534}:{n}" for n in (159, 161)),
    ]),
    ([_LN_SQUARE, _SQUARE], [f"rubi:{_534}:{n}" for n in (134, 136, 142)]),
    ([_LN_SQUARE, _SQUARE_INVERSE], [f"rubi@{RELEASE}:{_534}.m:{n}" for n in (147, 155, 161)]),
    (["Add[f, Multiply[g, x]]", _SQUARE], [f"rubi@{RELEASE}:{_534}.m:127", f"rubi:{_534}:115"]),
    (["Add[f, Multiply[g, x]]", _SQUARE_INVERSE], [f"rubi:{_534}:116"]),
]
_SHIFTED = ("Multiply[2, c, Add[d, Multiply[e, x]], "
            "Power[Multiply[Add[Multiply[c, d], e], Add[1, Multiply[c, x]]], -1]]")
_SHIFTED_WHY = ("the second logarithm in the result has no value over ℝ where its argument is negative and is not "
                "continuous over ℂ where it is a negative real number, although the integrand has a value there.")
_SHIFTED_JUMP = (" So over ℝ the result has a value exactly on what is kept. Over ℂ it jumps there by "
                 "2 pi i (a - b w)^{p}/e with tanh(w) = c d/e (checked numerically at 12 random points, not proved in Lean), "
                 "so the exclusion is necessary unless a = b w.")
_ONE_LOG_JUMPS = (" The new integral is continuous there and the logarithm has the factor e/(2 c), so the result jumps by "
                  "pi i e/c, which is never 0 (an argument by hand, not proved in Lean): the range is exact.")
_LOG_OF_POWER = f"Multiply[d, Add[a, Multiply[b, Log[{_CXN}]]]]"
_SHIFTED_POWER = ("the integrand contains ln(c x^n), which is not continuous where c x^n is a negative real number, and the "
                  "result and the new integral contain (e x)^(b d n), which is not continuous where e x is a negative "
                  "real number unless b d n is an integer.")
_SHIFT_JUMPS = (" On the first cut the integrand itself jumps, and on the second one the new integrand does (both by the "
                "jump of ln, checked by hand). Over ℂ, a function that is not continuous at a point has no antiderivative "
                "near it (proved in Lean: no_antiderivative_of_not_continuousAt in OSR/Toolkit/JumpNoAntiderivative.lean). If "
                "m is not an integer, the integrand has no value on the second cut, so nothing is lost there; if b d n is "
                "an integer, the second cut is not needed: see the variant integer_shift. By this argument the "
                "two together give the exact range for general parameters.")
_SEVEN_LOGS = [
    "Multiply[-1, b, x, Power[a, -1]]", _ABX, _CDX, "Multiply[-1, d, x, Power[c, -1]]",
    f"Multiply[a, {_CDX}, Power[Multiply[c, {_ABX}], -1]]",
    f"Multiply[-1, Add[Multiply[b, c], Multiply[-1, a, d]], x, Power[Multiply[a, {_CDX}], -1]]",
    f"Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[Multiply[b, {_CDX}], -1]]"]
_SEVEN_LOGS_WHY = (" The result jumps on six of the seven cuts (checked numerically at 14 random points of each, not proved in "
                   "Lean), so there the exclusion is necessary for general parameters. On the cut of "
                   "ln(-(b c - a d) x/(a (c + d x))) the jumps of this logarithm and of PolyLog[k, c (a + b x)/(a (c + d x))] "
                   "cancel (checked numerically in the same way); it is left out because in our definition PolyLog[k, z] has "
                   "no value where z is a real number of at least 1. With the principal value there, this cut "
                   "would not be needed.")
_551, _751 = ("5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n",
              "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n")
_NO_ROOT = (" The integrand has a value there. The result has none, so for the formula as RUBI writes it the range "
            "is exact.")
# Rules with a factor that RUBI takes as it is: core v2 states it as an unknown function of x.
UNKNOWN_FACTORS = {*(f"rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:{n}"
                     for n in (87, 88, 89)), "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:7",
                   *(f"rubi:{_5_3}5.3.6 Exponentials of inverse tangent:{n}" for n in (48, 63)),
                   *(f"rubi:{_5_3}5.3.4 u (a+b arctan(c x))^p:{n}" for n in range(111, 115))}
_1112 = "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n"
_PI = ("the result contains EllipticPi[n, phi, m], and over ℂ it has no value where 1 - n sin(phi)^2 or 1 - m sin(phi)^2 is a "
       "negative real number or 0. ")
_PI_KEPT = (" The integrand can have a value there. EllipticPi over ℂ is the integral along a path. Mathematica's EllipticPi "
            "has more jumps, and RUBI's formula does not hold for it there, so this rule is about our function, "
            "not Mathematica's (OSR/Heads/EllipticPi.lean).")
_PI_AXIS = (" For a real n > 1 and |Re phi| > pi/2 the value contains a principal value.")


def _over(u: str, v: str) -> str:
    return f"Multiply[{u}, Power[{v}, -1]]"


_ABX2, _CDX2, _EFX2 = (f"Add[{p}, Multiply[{q}, Power[x, 2]]]" for p, q in ("ab", "cd", "ef"))
_SINE = "Sin[Add[e, Multiply[f, x]]]"
_ABSIN = f"Add[a, Multiply[b, {_SINE}]]"
_1135 = "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r"
_1223 = "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p"
_4121 = "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n"
_CSC, _COT = _SINE.replace("Sin", "Csc", 1), _SINE.replace("Sin", "Cot", 1)


def _lin(p: str, q: str, k: str) -> str:
    return f"Add[{p}, Multiply[{q}, {k}]]"


def _pi_two(k: str, n: str) -> list:
    """1 - sin(phi)^2, 1 - m sin(phi)^2, and 1 - n sin(phi)^2 for the amplitude
    arcsin(√((a + b) (c + d k)/((c + d) (a + b k)))), where the last has the numerator `n`."""
    det, q = "Add[Multiply[b, c], Multiply[-1, a, d]]", _lin("a", "b", k)
    return [_over(f"Multiply[-1, {det}, Add[1, Multiply[-1, {k}]]]", f"Multiply[Add[c, d], {q}]"),
            _over(f"Multiply[{det}, Add[1, {k}]]", f"Multiply[Add[c, Multiply[-1, d]], {q}]"),
            _over(f"Multiply[-1, {det}]", f"Multiply[d, {q}]") if n == "d" else
            _over(f"Multiply[{det}, {k}]", f"Multiply[c, {q}]")]


_PI_ROOTS = ("Listed are 1 - sin(phi)^2, which is under the root in the derivative of the arcsin, 1 - m sin(phi)^2, and "
             "1 - n sin(phi)^2, as quotients. ")
_DEFGHI = "Add[Multiply[e, f], Multiply[-1, d, g]]"


def _pi_quadratic(b: str, s: str) -> list:
    """The cuts of 1.2.1.3 #161 and 1.1.2.9 #162 with the root `s`; `b` gives b + s for # = s."""
    plus, minus = b.replace("#", s), b.replace("#", f"Multiply[-1, {s}]")
    dx = "Add[d, Multiply[e, x]]"
    return [f"Add[{minus}, Multiply[2, c, x]]",
            _over(f"Multiply[{_DEFGHI}, Add[{plus}, Multiply[2, c, x]]]",
                  f"Multiply[Add[Multiply[2, c, f], Multiply[-1, g, {plus}]], {dx}]"),
            _over(f"Multiply[{_DEFGHI}, Add[Multiply[2, a], Multiply[{plus}, x]]]",
                  f"Multiply[Add[Multiply[{plus}, f], Multiply[-1, 2, a, g]], {dx}]"),
            _over(f"Multiply[-1, {_DEFGHI}]", f"Multiply[g, {dx}]")]


def _pi_quartic(b: str) -> list:
    """The cuts of 1.2.2.7 #13 to #16, #31, and #32: the quartic is a + b x^2 + c x^4."""
    s = f"Add[a, {b}Multiply[c, Power[x, 4]]]"
    square = "Multiply[a, Power[Add[1, Multiply[B, Power[A, -1], Power[x, 2]]], 2]]"
    factors = "Multiply[Add[d, Multiply[e, Power[x, 2]]], Add[Multiply[a, e], Multiply[c, d, Power[x, 2]]]]"
    return ["Add[1, Multiply[B, Power[A, -1], Power[x, 2]]]", _over(s, square),
            _over(factors, f"Multiply[d, e, {square}]"), _over(factors, f"Multiply[d, e, {s}]")]


def _signed(sign: str, u: str) -> str:
    return f"Multiply[{sign}{u}]" if sign else u


def _cubic(s: str, r: str, sign: str) -> list:
    """The cuts of 1.1.3.1 #57 and #58 and 1.1.3.7 #38 and #40: Y and X in OSR/Toolkit/EllipticCubic.lean."""
    y, root = f"Multiply[{r}, x]", _signed(sign, "Rt[3, 2]")
    square = f"Power[Add[Multiply[Add[1, {root}], {s}], {y}], 2]"
    q = f"Add[Power[{s}, 2], Multiply[-1, {r}, {s}, x], Multiply[Power[{r}, 2], Power[x, 2]]]"
    return [_over(q, square), _over(f"Multiply[{sign}{s}, Add[{s}, {y}]]", square)]


_1227 = "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p"
_1213 = "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p"
_1129 = "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p"
_4522, _4521, _4511 = ("4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n",
                       "4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n",
                       "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n")
_4123 = "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n"
_CSC_CX = "Csc[Add[c, Multiply[d, x]]]"
_1131, _1137 = ("1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p",
                "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p")
_CUBIC = ("the result contains the square roots of these two terms, which have no value where the term is a negative real "
          "number or its denominator is 0.")
_TAKEN_OUT = ("the new integral has a power of the listed expression, which has no value where the expression is a "
              "negative real number, unless the exponent is an integer, although the integrand can have one there.")
_NO_POWER = " So the exclusion is necessary when the exponent is not an integer; for an integer exponent it is not."
_FIXED_POWER = " The exponent is not an integer, so the exclusion is necessary."
_W_NO_VALUE = " The result has no value there, so the exclusion is necessary."
_INNER_JUMPS = (" The logarithm jumps by 2 pi i there, and with it the point at which the new integral is taken (an argument by "
                "hand, not proved in Lean), so the exclusion is necessary for general functions f.")
_LN_JUMPS = " It jumps by 2 pi i there, so the exclusion is necessary."
_W_EI = ("the result contains ExpIntegralEi[{0}] with W = {1}, which has no value over C where its argument is a "
         "negative real number, although the integrand has a value there.")
_W_EXPEI = ("the result contains ExpIntegralEi[z] with z = {}, which has no value over C where z is a negative real "
            "number, although the integrand has a value there.")
_W_2F1 = ("the result contains Hypergeometric2F1 of z = -b F^(e (c + d x))/a, which has no value over C where 1 - z is a "
          "negative real number or 0 (unless the first parameter is 0, -1, -2, ...), although the integrand can have a value there.")
_W_LINEAR = "Multiply[f, g, Add[c, Multiply[d, x]], Log[F], Power[d, -1]]"
_W_LINEAR_NEG = "Multiply[-1, f, g, Log[F], Power[d, -1], Add[c, Multiply[d, x]]]"
_W_POWER = "Multiply[b, Power[Add[c, Multiply[d, x]], n], Log[F]]"
_W_POWER_NEG = "Multiply[-1, b, Power[Add[c, Multiply[d, x]], n], Log[F]]"
_W_SQUARE = "Multiply[Power[Add[b, Multiply[2, c, x]], 2], Log[F], Power[Multiply[4, c], -1]]"
_W_NESTED_NEG = "Multiply[-1, d, Power[Multiply[c, Power[Add[a, Multiply[b, x]], n]], m], Log[F]]"
_W_LN_PARTS = ("the result contains the logarithm of {}, which jumps by 2 pi i where that is a negative real number, "
               "although the integrand has a value there. The logarithm of the integrand jumps on its own cut.")
_W_LN_PARTS_X = ("the result contains the logarithm of d + e x, which jumps by 2 pi i where that is a negative real number, "
                 "although the integrand has a value there.")
_TWO_FACTORS = ("the result contains a power of 1 + e1 e2 x^2/(d1 d2), which is not continuous over C where that is a negative "
                "real number (unless the exponent is an integer), although the integrand can have a value there.")
_LN_TWO_POWERS = f"Multiply[e, Power[{_ABX}, n], Power[{_CDX}, mn]]"
_Y_ABX = f"Multiply[-1, Add[Multiply[b, c], Multiply[-1, a, d]], Power[Multiply[d, {_ABX}], -1]]"
_Y_CDX = f"Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[Multiply[b, {_CDX}], -1]]"
_FGX, _GHX = "Add[f, Multiply[g, x]]", "Add[g, Multiply[h, x]]"
_W_RATIO_POWER = ("the new integral contains the power m of (a + b x)/(c + d x), which has no value over C where that is a "
                  "negative real number (unless m is an integer), although the integrand can have a value there.")
_C_RATIO_POWER = (" The integral has no value there (checked numerically at 12 random points, not proved in Lean), so the "
                  "exclusion is necessary for general parameters.")
_W_SPLIT_LOG = ("the result contains the logarithms of the two factors and of the whole product, each of which jumps by 2 pi i "
                "where its argument is a negative real number, although the integrand has a value there.")
_W_SPLIT_POWERS = ("the result contains the logarithms of (a + b x)^(p r), of (c + d x)^(q r), and of the whole product, each "
                   "of which jumps by 2 pi i where its argument is a negative real number, although the integrand has a "
                   "value there. For integers p and q the integrand also has a value where a + b x or c + d x is a negative "
                   "real number, but the two powers have none there (unless p r or q r is an integer).")
_C_SPLIT_POWERS = (" The result jumps on the cuts of the three logarithms and has no value on the cuts of the two powers "
                   "(checked numerically at 12 random points of each cut, not proved in Lean), so the exclusion is "
                   "necessary for general parameters.")
_CDEX = "Multiply[c, Power[Add[d, Multiply[e, x]], n]]"
_Y_FGX = f"Multiply[e, {_FGX}, Power[Add[Multiply[e, f], Multiply[-1, d, g]], -1]]"
_LN_X_CUT = _W_LN_PARTS.format("x")
_W_ROOT_FACTOR = ("the result contains the square root of 1 + g1 g2 x^2/(f1 f2), which has no value over C where that is a "
                  "negative real number, although the integrand can have a value there.")
_3_5 = "3 Logarithms/3.5 Miscellaneous logarithms"
_CXN = "Multiply[c, Power[x, n]]"
_LN_ROOT = "Add[d, Multiply[e, x], Multiply[f, Sqrt[Add[a, {}Multiply[c, Power[x, 2]]]]]]"
_W_GAMMA = ("the result contains Gamma[s, z] and a power of z with z = {}, which have no value over C where z is a "
            "negative real number (unless s is a positive integer), although the integrand has a value there.")
_W_LN = ("the result contains the logarithm of ProductLog[a x^n], which is not continuous over C where "
         "ProductLog[a x^n] is a negative real number, although the integrand has a value there.")
_516 = "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine"
_TWO_LINEAR = ("Multiply[2, c, Add[d, Multiply[e, x]], "
               "Power[Multiply[Add[Multiply[c, d], Multiply[ImaginaryI, e]], Add[1, Multiply[-1, ImaginaryI, c, x]]], -1]]")
BRANCH_CUTS = {
    **{f"rubi:{_1131}:{n}": ([], _cubic("s[b, a]", "r[b, a]", g), _CUBIC, _NO_ROOT) for n, g in ((57, ""), (58, "-1, "))},
    **{f"rubi:{_1137}:{n}": ([], _cubic("s[d, c]", f"Multiply[s[d, c], Multiply[Add[1, {_signed(g, 'Rt[3, 2]')}], d, Power[c, -1]]]", h),
                             _CUBIC, _NO_ROOT) for n, g, h in ((38, "-1, ", ""), (40, "", "-1, "))},
    # A constant taken out of a power: (path, ((rule, base of the power in the new integral), ...))
    **{f"{path}:{n}": ([], [cut], _TAKEN_OUT, _NO_POWER) for path, cuts in (
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n", (
            (28, "Add[1, Multiply[Multiply[d, x], Power[c, -1]]]"),
            (29, "Multiply[Multiply[Multiply[-1, d], x], Power[c, -1]]"),
            (32, "Multiply[Multiply[b, Add[c, Multiply[d, x]]], Power[Add[Multiply[b, c], Multiply[Multiply[-1, a], d]], -1]]"),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m", (
            (50, "Multiply[Multiply[b, Add[c, Multiply[d, x]]], Power[Add[Multiply[b, c], Multiply[Multiply[-1, a], d]], -1]]"),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m", (
            (75, "Add[1, Multiply[Multiply[d, x], Power[c, -1]]]"),
            (77, "Multiply[Multiply[b, Add[c, Multiply[d, x]]], Power[Add[Multiply[b, c], Multiply[Multiply[-1, a], d]], -1]]"),
            (79, "Multiply[Multiply[b, Add[e, Multiply[f, x]]], Power[Add[Multiply[b, e], Multiply[Multiply[-1, a], f]], -1]]"),
            (80, "Multiply[Multiply[b, Add[c, Multiply[d, x]]], Power[Add[Multiply[b, c], Multiply[Multiply[-1, a], d]], -1]]"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p", (
            (63, "Add[1, Multiply[Multiply[d, x], Power[c, -1]]]"),
            (65, "Multiply[Multiply[b, Add[c, Multiply[d, x]]], Power[Add[Multiply[b, c], Multiply[Multiply[-1, a], d]], -1]]"),
            (67, "Multiply[Multiply[b, Add[e, Multiply[f, x]]], Power[Add[Multiply[b, e], Multiply[Multiply[-1, a], f]], -1]]"),
            (68, "Multiply[Multiply[b, Add[c, Multiply[d, x]]], Power[Add[Multiply[b, c], Multiply[Multiply[-1, a], d]], -1]]"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p", (
            (33, "Add[1, Multiply[Multiply[b, Power[x, 2]], Power[a, -1]]]"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p", (
            (32, "x"),
            (35, "x"),
            (39, "x"),
            (41, "Add[1, Multiply[Multiply[b, Power[x, 2]], Power[a, -1]]]"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q", (
            (70, "Add[1, Multiply[Multiply[b, Power[x, 2]], Power[a, -1]]]"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q", (
            (32, "x"),
            (85, "Add[1, Multiply[Multiply[b, Power[x, 2]], Power[a, -1]]]"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p", (
            (33, "Add[1, Multiply[Multiply[d, x], Power[c, -1]]]"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p", (
            (43, "Add[1, Multiply[Multiply[b, Power[x, n]], Power[a, -1]]]"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p", (
            (70, "x"),
            (71, "x"),
            (74, "x"),
            (75, "x"),
            (79, "x"),
            (81, "Add[1, Multiply[Multiply[b, Power[x, n]], Power[a, -1]]]"),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m", (
            (98, "x"),
            (99, "x"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q", (
            (52, "Add[1, Multiply[Multiply[b, Power[x, n]], Power[a, -1]]]"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q", (
            (3, "x"),
            (66, "Add[1, Multiply[Multiply[b, Power[x, n]], Power[a, -1]]]"),
            (71, "x"),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m", (
            (81, "x"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r", (
            (3, "x"),
            (23, "x"),
            (32, "x"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p", (
            (5, "x"),
            (15, "x"),
            (19, "x"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q", (
            (8, "x"),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m", (
            (43, "Add[1, Multiply[Multiply[e, x], Power[d, -1]]]"),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p", (
            (52, "Add[1, Multiply[Multiply[e, x], Power[d, -1]]]"),
            (53, "Add[1, Multiply[Multiply[e, x], Power[d, -1]]]"),
            (90, "x"),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p", (
            (28, "x"),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p", (
            (5, "x"),
            (6, "x"),
            (99, "x"),
            (102, "x"),
        )),
        ("rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p", (
            (6, "x"),
            (14, "Add[1, Multiply[Multiply[e, Power[d, -1]], Power[x, 2]]]"),
        )),
        ("rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent", (
            (18, "Add[1, Multiply[Power[a, 2], Power[x, 2]]]"),
            (27, "Add[1, Multiply[Power[a, 2], Power[x, 2]]]"),
            (30, "Add[1, Multiply[Power[a, 2], Power[x, 2]]]"),
        )),
        ("rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p", (
            (15, "x"),
            (16, "x"),
        )),
        ("rubi:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p", (
            (13, "x"),
            (14, "x"),
        )),
        ("rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p", (
            (17, "x"),
            (18, "x"),
        )),
        ("rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent", (
            (21, "Add[1, Multiply[Multiply[-1, Power[a, 2]], Power[x, 2]]]"),
            (31, "Add[1, Multiply[Multiply[-1, Power[a, 2]], Power[x, 2]]]"),
            (34, "Add[1, Multiply[Multiply[-1, Power[a, 2]], Power[x, 2]]]"),
            (60, "Add[1, Multiply[d, Power[Multiply[c, x], -1]]]"),
            (75, "Add[1, Multiply[Multiply[-1, 1], Power[Multiply[Power[a, 2], Power[x, 2]], -1]]]"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p", (
            (173, "x"),
        )),
        ("rubi:2 Exponentials/2.3 Miscellaneous exponentials", (
            (20, "Add[c, Multiply[d, x]]"),
        )),
        ("rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n", (
            (27, "Add[1, Multiply[Multiply[-1, Power[c, 2]], Power[x, 2]]]"),
            (28, "Add[1, Multiply[Multiply[-1, Power[c, 2]], Power[x, 2]]]"),
            (31, "Add[1, Multiply[Multiply[-1, Power[c, 2]], Power[x, 2]]]"),
            (32, "Add[1, Multiply[Multiply[-1, Power[c, 2]], Power[x, 2]]]"),
        )),
        ("rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n", (
            (14, "Add[1, Multiply[Power[c, 2], Power[x, 2]]]"),
            (16, "Add[1, Multiply[Power[c, 2], Power[x, 2]]]"),
        )),
    ) for n, cut in cuts},
    # end of the constants taken out
    # Bases of a factor that is constant between its cuts: (path, extent, ((rule, bases), ...))
    **{f"{path}:{n}": ([], cuts, _TAKEN_OUT, extent) for path, extent, rules in (
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p", _NO_POWER, (
            (92, ["Add[Multiply[c, e], Multiply[Multiply[d, f], Power[x, 2]]]"]),
            (154, ["Add[d, Multiply[e, x]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, Power[e, -1]], x]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p", _NO_POWER, (
            (19, ["Add[Multiply[b, Power[2, -1]], Multiply[c, x]]"]),
            (47, ["x", "Add[b, Multiply[c, x]]"]),
            (49, ["Add[1, Multiply[Multiply[e, x], Power[d, -1]]]", "Multiply[Add[d, Multiply[Multiply[-1, e], x]], Power[d, -1]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, x], Power[e, -1]]]"]),
            (51, ["Add[1, Multiply[Multiply[e, x], Power[d, -1]]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, x], Power[e, -1]]]"]),
            (86, ["Add[Multiply[a, d], Multiply[Multiply[c, e], Power[x, 3]]]"]),
            (88, ["x", "Add[b, Multiply[c, x]]"]),
            (122, ["Add[Add[Multiply[Multiply[Multiply[-1, a], c], Power[Add[Power[b, 2], Multiply[Multiply[Multiply[-1, 4], a], c]], -1]], Multiply[Multiply[Multiply[Multiply[-1, b], c], x], Power[Add[Power[b, 2], Multiply[Multiply[Multiply[-1, 4], a], c]], -1]]], Multiply[Multiply[Multiply[-1, Power[c, 2]], Power[x, 2]], Power[Add[Power[b, 2], Multiply[Multiply[Multiply[-1, 4], a], c]], -1]]]"]),
            (124, ["Add[1, Multiply[Multiply[c, Power[x, 2]], Power[a, -1]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p", _NO_POWER, (
            (8, ["Add[Multiply[b, Power[2, -1]], Multiply[c, x]]"]),
            (47, ["Add[Multiply[a, d], Multiply[Multiply[c, e], Power[x, 3]]]"]),
            (79, ["x"]),
            (80, ["x"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p", _NO_POWER, (
            (84, ["Add[Multiply[b, Power[2, -1]], Multiply[c, x]]"]),
            (87, ["Add[Multiply[d, f], Multiply[Multiply[e, g], Power[x, 2]]]"]),
            (104, ["Add[Multiply[a, d], Multiply[Multiply[c, e], Power[x, 3]]]"]),
            (130, ["x"]),
            (146, ["x", "Add[b, Multiply[c, x]]"]),
            (153, ["Add[d, Multiply[e, x]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, Power[e, -1]], x]]"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p", _FIXED_POWER, (
            (21, ["Add[1, Multiply[a, Power[Multiply[b, Power[x, 4]], -1]]]"]),
            (24, ["Add[1, Multiply[a, Power[Multiply[b, Power[x, 2]], -1]]]"]),
            (38, ["Add[1, Multiply[a, Power[Multiply[b, Power[x, 4]], -1]]]"]),
            (42, ["Add[1, Multiply[a, Power[Multiply[b, Power[x, 2]], -1]]]"]),
            (45, ["x"]),
            (82, ["Add[Multiply[a1, a2], Multiply[Multiply[b1, b2], Power[x, Multiply[2, n]]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p", _FIXED_POWER, (
            (4, ["x", "Add[b, Multiply[c, Power[x, 2]]]"]),
            (5, ["Add[d, Multiply[e, Power[x, 2]]]"]),
            (6, ["Add[Multiply[b, Power[2, -1]], Multiply[c, Power[x, 2]]]"]),
            (9, ["Add[d, Multiply[e, Power[x, 2]]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, Power[e, -1]], Power[x, 2]]]"]),
            (10, ["Add[d, Multiply[e, Power[x, 2]]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, Power[e, -1]], Power[x, 2]]]"]),
            (27, ["Add[1, Multiply[Multiply[c, Power[x, 4]], Power[a, -1]]]"]),
            (36, ["Add[1, Multiply[Multiply[c, Power[x, 4]], Power[a, -1]]]"]),
            (46, ["Add[1, Multiply[Multiply[e, Power[d, -1]], Power[x, 2]]]", "Add[Add[1, Multiply[Multiply[b, Power[a, -1]], Power[x, 2]]], Multiply[Multiply[c, Power[a, -1]], Power[x, 4]]]"]),
            (47, ["Add[e, Multiply[d, Power[Power[x, 2], -1]]]", "Add[Add[c, Multiply[b, Power[Power[x, 2], -1]]], Multiply[a, Power[Power[x, 4], -1]]]"]),
            (48, ["Add[e, Multiply[d, Power[Power[x, 2], -1]]]", "Add[c, Multiply[a, Power[Power[x, 4], -1]]]"]),
            (50, ["Add[1, Multiply[Multiply[e, Power[d, -1]], Power[x, 2]]]", "Add[Add[1, Multiply[Multiply[b, Power[a, -1]], Power[x, 2]]], Multiply[Multiply[c, Power[a, -1]], Power[x, 4]]]"]),
            (51, ["Add[Add[c, Multiply[b, Power[Power[x, 2], -1]]], Multiply[a, Power[Power[x, 4], -1]]]", "Add[e, Multiply[d, Power[Power[x, 2], -1]]]"]),
            (52, ["Add[c, Multiply[a, Power[Power[x, 4], -1]]]", "Add[e, Multiply[d, Power[Power[x, 2], -1]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p", _FIXED_POWER, (
            (3, ["Multiply[f, x]"]),
            (4, ["Multiply[f, x]"]),
            (8, ["Add[Multiply[b, Power[2, -1]], Multiply[c, Power[x, 2]]]"]),
            (13, ["Add[d, Multiply[e, Power[x, 2]]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, Power[e, -1]], Power[x, 2]]]"]),
            (14, ["Add[d, Multiply[e, Power[x, 2]]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, Power[e, -1]], Power[x, 2]]]"]),
            (71, ["Add[e, Multiply[d, Power[Power[x, 2], -1]]]", "Add[Add[c, Multiply[b, Power[Power[x, 2], -1]]], Multiply[a, Power[Power[x, 4], -1]]]"]),
            (72, ["Add[e, Multiply[d, Power[Power[x, 2], -1]]]", "Add[c, Multiply[a, Power[Power[x, 4], -1]]]"]),
            (75, ["x"]),
        )),
        ("rubi:2 Exponentials/2.3 Miscellaneous exponentials", _NO_POWER, (
            (84, ["Add[a, Multiply[b, Power[F, Add[Add[w0, Multiply[w1, x]], Multiply[-1, Add[v0, Multiply[v1, x]]]]]]]"]),
            (85, ["Add[a, Multiply[b, Exp[Add[Multiply[Log[G], Add[w0, Multiply[w1, x]]], Multiply[Multiply[-1, Log[F]], Add[v0, Multiply[v1, x]]]]]]]"]),
        )),
        ("rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n", _NO_POWER, (
            (9, ["Add[-1, Exp[Multiply[2, Add[d, Multiply[e, x]]]]]"]),
            (10, ["Add[1, Exp[Multiply[2, Add[d, Multiply[e, x]]]]]"]),
            (21, ["Add[1, Exp[Multiply[2, Add[d, Multiply[e, x]]]]]"]),
            (22, ["Add[1, Multiply[-1, Exp[Multiply[-2, Add[d, Multiply[e, x]]]]]]"]),
            (26, ["Cosh[Add[Add[Multiply[d, Power[2, -1]], Multiply[Multiply[-1, f, Pi], Power[Multiply[4, g], -1]]], Multiply[Multiply[e, x], Power[2, -1]]]]"]),
            (27, ["Cosh[Add[Multiply[d, Power[2, -1]], Multiply[Multiply[e, x], Power[2, -1]]]]"]),
            (28, ["Sinh[Add[Multiply[d, Power[2, -1]], Multiply[Multiply[e, x], Power[2, -1]]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n", _NO_POWER, (
            (9, ["Add[Multiply[a, c], Multiply[Multiply[b, d], Power[x, 2]]]"]),
            (24, ["Add[Add[Multiply[a, c], Multiply[Add[Multiply[b, c], Multiply[a, d]], x]], Multiply[Multiply[b, d], Power[x, 2]]]"]),
            (25, ["Add[Add[Multiply[a, c], Multiply[Add[Multiply[b, c], Multiply[a, d]], x]], Multiply[Multiply[b, d], Power[x, 2]]]"]),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m", _NO_POWER, (
            (36, ["Add[Multiply[Multiply[Multiply[-1, c], f], Power[Add[Multiply[d, e], Multiply[Multiply[-1, c], f]], -1]], Multiply[Multiply[Multiply[Multiply[-1, d], f], x], Power[Add[Multiply[d, e], Multiply[Multiply[-1, c], f]], -1]]]"]),
            (38, ["Add[Multiply[Multiply[Multiply[-1, c], f], Power[Add[Multiply[d, e], Multiply[Multiply[-1, c], f]], -1]], Multiply[Multiply[Multiply[Multiply[-1, d], f], x], Power[Add[Multiply[d, e], Multiply[Multiply[-1, c], f]], -1]]]"]),
            (40, ["Multiply[Multiply[-1, b], x]"]),
            (41, ["Add[1, Multiply[Multiply[d, x], Power[c, -1]]]", "Add[1, Multiply[Multiply[f, x], Power[e, -1]]]"]),
            (45, ["Multiply[Multiply[b, Add[c, Multiply[d, x]]], Power[Add[Multiply[b, c], Multiply[Multiply[-1, a], d]], -1]]", "Multiply[Multiply[b, Add[e, Multiply[f, x]]], Power[Add[Multiply[b, e], Multiply[Multiply[-1, a], f]], -1]]"]),
            (48, ["Add[1, Multiply[Multiply[d, x], Power[c, -1]]]", "Add[1, Multiply[Multiply[f, x], Power[e, -1]]]"]),
            (53, ["Add[Multiply[Multiply[b, c], Power[Add[Multiply[b, c], Multiply[Multiply[-1, a], d]], -1]], Multiply[Multiply[Multiply[b, d], x], Power[Add[Multiply[b, c], Multiply[Multiply[-1, a], d]], -1]]]"]),
            (54, ["Add[Multiply[Multiply[b, e], Power[Add[Multiply[b, e], Multiply[Multiply[-1, a], f]], -1]], Multiply[Multiply[Multiply[b, f], x], Power[Add[Multiply[b, e], Multiply[Multiply[-1, a], f]], -1]]]"]),
            (59, ["Add[Multiply[a, c], Multiply[Multiply[b, d], Power[x, 2]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p", _NO_POWER, (
            (33, ["Add[Multiply[Multiply[Multiply[-1, c], f], Power[Add[Multiply[d, e], Multiply[Multiply[-1, c], f]], -1]], Multiply[Multiply[Multiply[Multiply[-1, d], f], x], Power[Add[Multiply[d, e], Multiply[Multiply[-1, c], f]], -1]]]"]),
            (35, ["Add[Multiply[Multiply[Multiply[-1, c], f], Power[Add[Multiply[d, e], Multiply[Multiply[-1, c], f]], -1]], Multiply[Multiply[Multiply[Multiply[-1, d], f], x], Power[Add[Multiply[d, e], Multiply[Multiply[-1, c], f]], -1]]]"]),
            (37, ["Multiply[Multiply[-1, b], x]"]),
            (38, ["Add[1, Multiply[Multiply[d, x], Power[c, -1]]]", "Add[1, Multiply[Multiply[f, x], Power[e, -1]]]"]),
            (40, ["Multiply[Multiply[b, Add[c, Multiply[d, x]]], Power[Add[Multiply[b, c], Multiply[Multiply[-1, a], d]], -1]]", "Multiply[Multiply[b, Add[e, Multiply[f, x]]], Power[Add[Multiply[b, e], Multiply[Multiply[-1, a], f]], -1]]"]),
            (43, ["Add[1, Multiply[Multiply[d, x], Power[c, -1]]]", "Add[1, Multiply[Multiply[f, x], Power[e, -1]]]"]),
            (47, ["Add[Multiply[Multiply[b, c], Power[Add[Multiply[b, c], Multiply[Multiply[-1, a], d]], -1]], Multiply[Multiply[Multiply[b, d], x], Power[Add[Multiply[b, c], Multiply[Multiply[-1, a], d]], -1]]]"]),
            (48, ["Add[Multiply[Multiply[b, e], Power[Add[Multiply[b, e], Multiply[Multiply[-1, a], f]], -1]], Multiply[Multiply[Multiply[b, f], x], Power[Add[Multiply[b, e], Multiply[Multiply[-1, a], f]], -1]]]"]),
            (51, ["Add[Multiply[a, c], Multiply[Multiply[b, d], Power[x, 2]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q", _NO_POWER, (
            (19, ["x"]),
            (22, ["Add[c, Multiply[d, Power[x, n]]]"]),
            (26, ["Add[Multiply[-1, c], Multiply[Multiply[-1, d], Power[x, 2]]]", "Add[Multiply[Multiply[-1, a], c], Multiply[Multiply[Multiply[-1, b], d], Power[x, 4]]]"]),
            (27, ["Add[Multiply[a, c], Multiply[Multiply[b, d], Power[x, 4]]]"]),
            (65, ["Add[1, Multiply[Multiply[b, Power[x, 2]], Power[a, -1]]]", "Add[1, Multiply[Multiply[Multiply[-1, b], Power[x, 2]], Power[a, -1]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q", _NO_POWER, (
            (29, ["Add[Multiply[a, c], Multiply[Multiply[b, d], Power[x, 4]]]"]),
            (31, ["x"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p", _NO_POWER, (
            (1, ["x"]),
            (23, ["Add[1, Multiply[Multiply[b, Power[x, 4]], Power[a, -1]]]"]),
            (35, ["Add[1, Multiply[a, Power[Multiply[b, Power[x, 4]], -1]]]"]),
            (49, ["Add[Multiply[a1, a2], Multiply[Multiply[b1, b2], Power[x, Multiply[2, n]]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r", _NO_POWER, (
            (2, ["x"]),
            (31, ["x", "Add[d, Multiply[c, Power[x, n]]]"]),
            (36, ["Add[Multiply[e1, e2], Multiply[Multiply[f1, f2], Power[x, n]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p", _NO_POWER, (
            (2, ["Add[Multiply[b, Power[2, -1]], Multiply[c, x]]"]),
            (43, ["x", "Add[b, Multiply[c, x]]"]),
            (45, ["Add[d, Multiply[e, x]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, Power[e, -1]], x]]"]),
            (46, ["Add[d, Multiply[e, x]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, Power[e, -1]], x]]"]),
            (53, ["Add[Multiply[d, f], Multiply[Multiply[e, g], Power[x, 2]]]"]),
            (54, ["Add[Multiply[d, f], Multiply[Multiply[e, g], Power[x, 2]]]"]),
            (67, ["Add[Multiply[a, d], Multiply[Multiply[c, e], Power[x, 3]]]"]),
            (107, ["x"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p", _NO_POWER, (
            (1, ["Add[d, Multiply[e, Power[x, n]]]"]),
            (2, ["Add[Multiply[b, Power[2, -1]], Multiply[c, Power[x, n]]]"]),
            (10, ["x", "Add[b, Multiply[c, Power[x, n]]]"]),
            (13, ["Add[d, Multiply[e, Power[x, n]]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, Power[e, -1]], Power[x, n]]]"]),
            (14, ["Add[d, Multiply[e, Power[x, n]]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, Power[e, -1]], Power[x, n]]]"]),
            (43, ["x", "Add[1, Multiply[Multiply[d, Power[x, n]], Power[e, -1]]]"]),
            (44, ["x", "Add[1, Multiply[Multiply[d, Power[x, Multiply[-1, mn]]], Power[e, -1]]]"]),
            (45, ["x", "Add[Add[c, Multiply[b, Power[x, n]]], Multiply[a, Power[x, Multiply[2, n]]]]"]),
            (46, ["x", "Add[c, Multiply[a, Power[x, Multiply[2, n]]]]"]),
            (48, ["x", "Add[Add[b, Multiply[a, Power[x, n]]], Multiply[c, Power[x, Multiply[2, n]]]]"]),
            (49, ["Add[b, Multiply[Multiply[2, c], Power[x, n]]]"]),
            (52, ["Add[d, Multiply[e, Power[x, n]]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, Power[e, -1]], Power[x, n]]]"]),
            (53, ["Add[d, Multiply[e, Power[x, n]]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, Power[e, -1]], Power[x, n]]]"]),
            (55, ["Add[Multiply[d1, d2], Multiply[Multiply[e1, e2], Power[x, n]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p", _NO_POWER, (
            (12, ["Add[Multiply[b, Power[2, -1]], Multiply[c, Power[x, n]]]"]),
            (19, ["Add[d, Multiply[e, Power[x, n]]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, Power[e, -1]], Power[x, n]]]"]),
            (20, ["Add[d, Multiply[e, Power[x, n]]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, Power[e, -1]], Power[x, n]]]"]),
            (85, ["x"]),
            (94, ["x", "Add[1, Multiply[Multiply[d, Power[x, n]], Power[e, -1]]]"]),
            (95, ["x", "Add[1, Multiply[Multiply[d, Power[x, Multiply[-1, mn]]], Power[e, -1]]]"]),
            (97, ["x", "Add[c, Multiply[a, Power[x, Multiply[2, n]]]]"]),
            (98, ["x"]),
            (101, ["x", "Add[Add[b, Multiply[a, Power[x, n]]], Multiply[c, Power[x, Multiply[2, n]]]]"]),
            (104, ["Add[Multiply[d1, d2], Multiply[Multiply[e1, e2], Power[x, n]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q", _NO_POWER, (
            (70, ["x", "Add[d, Multiply[c, Power[x, n]]]"]),
            (74, ["Add[Multiply[a1, a2], Multiply[Multiply[b1, b2], Power[x, n]]]"]),
            (75, ["Add[Multiply[a1, a2], Multiply[Multiply[b1, b2], Power[x, n]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r", _NO_POWER, (
            (18, ["Add[1, Multiply[Multiply[d, Power[c, -1]], Power[x, 2]]]"]),
            (43, ["x", "Add[d, Multiply[c, Power[x, n]]]"]),
            (45, ["Add[Multiply[e1, e2], Multiply[Multiply[f1, f2], Power[x, n]]]"]),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m", _NO_POWER, (
            (5, ["Add[Multiply[b, Power[2, -1]], Multiply[c, x]]"]),
            (41, ["x", "Add[b, Multiply[c, x]]"]),
            (77, ["x", "Add[b, Multiply[c, x]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (a+b x+c x^2)^p (d+e x+f x^2)^q", _NO_POWER, (
            (2, ["Add[Add[d, Multiply[e, x]], Multiply[f, Power[x, 2]]]"]),
            (3, ["Add[b, Multiply[Multiply[2, c], x]]"]),
            (4, ["Add[b, Multiply[Multiply[2, c], x]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q", _NO_POWER, (
            (26, ["Add[b, Multiply[Multiply[2, c], x]]"]),
            (27, ["Add[b, Multiply[Multiply[2, c], x]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q", _NO_POWER, (
            (2, ["Add[Add[d, Multiply[e, x]], Multiply[f, Power[x, 2]]]"]),
            (3, ["Add[b, Multiply[Multiply[2, c], x]]"]),
            (4, ["Add[b, Multiply[Multiply[2, c], x]]"]),
            (12, ["Add[1, Multiply[Multiply[c, Power[x, 2]], Power[a, -1]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 (a+b x+c x^2)^p (d+e x+f x^2)^q (A+B x+C x^2)", _NO_POWER, (
            (3, ["Add[Add[d, Multiply[e, x]], Multiply[f, Power[x, 2]]]"]),
            (4, ["Add[Add[d, Multiply[e, x]], Multiply[f, Power[x, 2]]]"]),
            (5, ["Add[b, Multiply[Multiply[2, c], x]]"]),
            (6, ["Add[b, Multiply[Multiply[2, c], x]]"]),
            (7, ["Add[b, Multiply[Multiply[2, c], x]]"]),
            (8, ["Add[b, Multiply[Multiply[2, c], x]]"]),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m", _NO_POWER, (
            (6, ["Add[d, Multiply[e, Power[x, n]]]"]),
            (8, ["Add[1, Multiply[Multiply[Multiply[2, c], Power[x, n]], Power[b, -1]]]"]),
            (9, ["Add[d, Multiply[Multiply[-1, e], Power[x, n]]]"]),
            (13, ["Add[1, Multiply[Multiply[c, Power[x, 4]], Power[a, -1]]]"]),
            (19, ["Add[d, Multiply[e, Power[x, n]]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, Power[e, -1]], Power[x, n]]]"]),
            (20, ["Add[d, Multiply[e, Power[x, n]]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, Power[e, -1]], Power[x, n]]]"]),
            (27, ["x", "Add[b, Multiply[c, Power[x, 2]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p", _NO_POWER, (
            (7, ["Add[1, Multiply[Multiply[Multiply[2, c], Power[x, 2]], Power[b, -1]]]"]),
            (20, ["Add[1, Multiply[Multiply[Multiply[2, c], Power[x, 2]], Power[Add[b, Rt[Add[Power[b, 2], Multiply[Multiply[Multiply[-1, 4], a], c]], 2]], -1]]]", "Add[1, Multiply[Multiply[Multiply[2, c], Power[x, 2]], Power[Add[b, Multiply[-1, Rt[Add[Power[b, 2], Multiply[Multiply[Multiply[-1, 4], a], c]], 2]]], -1]]]"]),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m", _NO_POWER, (
            (3, ["Add[Multiply[b, Power[2, -1]], Multiply[c, x]]"]),
            (21, ["Add[Multiply[Multiply[Multiply[-1, c], x], Power[b, -1]], Multiply[Multiply[Multiply[-1, Power[c, 2]], Power[x, 2]], Power[Power[b, 2], -1]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p", _NO_POWER, (
            (2, ["Add[1, Multiply[Multiply[Multiply[2, c], Power[x, 2]], Power[b, -1]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p", _NO_POWER, (
            (5, ["Add[1, Multiply[Multiply[Multiply[2, c], Power[x, n]], Power[b, -1]]]"]),
            (25, ["Add[1, Multiply[Multiply[Multiply[2, c], Power[x, n]], Power[Add[b, Rt[Add[Power[b, 2], Multiply[Multiply[Multiply[-1, 4], a], c]], 2]], -1]]]", "Add[1, Multiply[Multiply[Multiply[2, c], Power[x, n]], Power[Add[b, Multiply[-1, Rt[Add[Power[b, 2], Multiply[Multiply[Multiply[-1, 4], a], c]], 2]]], -1]]]"]),
            (27, ["x", "Add[Add[b, Multiply[a, Power[x, n]]], Multiply[c, Power[x, Multiply[2, n]]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.8 P(x) (a+b x+c x^2)^p", _NO_POWER, (
            (3, ["Add[b, Multiply[Multiply[2, c], x]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p", _NO_POWER, (
            (5, ["Add[b, Multiply[Multiply[2, c], x]]"]),
            (13, ["Add[d, Multiply[e, x]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, Power[e, -1]], x]]"]),
            (14, ["Add[d, Multiply[e, x]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, Power[e, -1]], x]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.5 P(x) (a+b x^2+c x^4)^p", _NO_POWER, (
            (4, ["Add[b, Multiply[Multiply[2, c], Power[x, 2]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p", _NO_POWER, (
            (4, ["Add[b, Multiply[Multiply[2, c], Power[x, 2]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p", _NO_POWER, (
            (4, ["Add[b, Multiply[Multiply[2, c], Power[x, n]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p", _NO_POWER, (
            (5, ["Add[b, Multiply[Multiply[2, c], Power[x, n]]]"]),
            (7, ["x"]),
            (13, ["x"]),
            (14, ["x"]),
            (15, ["x"]),
            (17, ["x"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p", _NO_POWER, (
            (5, ["Add[d, Multiply[e, Power[x, 2]]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, Power[e, -1]], Power[x, 2]]]"]),
            (6, ["Add[d, Multiply[e, Power[x, 2]]]", "Add[Multiply[a, Power[d, -1]], Multiply[Multiply[c, Power[e, -1]], Power[x, 2]]]"]),
            (13, ["Add[A, Multiply[B, Power[x, 2]]]", "Add[Multiply[a, Power[A, -1]], Multiply[Multiply[c, Power[x, 2]], Power[B, -1]]]"]),
            (14, ["Add[A, Multiply[B, Power[x, 2]]]", "Add[Multiply[a, Power[A, -1]], Multiply[Multiply[c, Power[x, 2]], Power[B, -1]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.1 (a+b x^n+c x^(2 n))^p", _NO_POWER, (
            (3, ["Add[b, Multiply[Multiply[2, c], Power[x, n]]]"]),
            (6, ["Add[1, Multiply[Multiply[Multiply[2, c], Power[x, n]], Power[Add[b, Rt[Add[Power[b, 2], Multiply[Multiply[Multiply[-1, 4], a], c]], 2]], -1]]]", "Add[1, Multiply[Multiply[Multiply[2, c], Power[x, n]], Power[Add[b, Multiply[-1, Rt[Add[Power[b, 2], Multiply[Multiply[Multiply[-1, 4], a], c]], 2]]], -1]]]"]),
            (9, ["x", "Add[Add[b, Multiply[a, Power[x, n]]], Multiply[c, Power[x, Multiply[2, n]]]]"]),
        )),
        ("rubi:9 Miscellaneous/9.4 Miscellaneous integration rules", _NO_POWER, (
            (12, ["x", "Add[1, Multiply[Multiply[a, Power[x, Multiply[-1, n]]], Power[b, -1]]]"]),
            (16, ["Add[b, Multiply[Multiply[2, c], Power[x, n]]]"]),
        )),
        ("rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p", _NO_POWER, (
            (3, ["Add[b, Multiply[Multiply[2, c], Power[Sin[Add[d, Multiply[e, x]]], n]]]"]),
            (4, ["Add[b, Multiply[Multiply[2, c], Power[Cos[Add[d, Multiply[e, x]]], n]]]"]),
            (7, ["Add[b, Multiply[Multiply[2, c], Power[Sin[Add[d, Multiply[e, x]]], n]]]"]),
            (8, ["Add[b, Multiply[Multiply[2, c], Power[Cos[Add[d, Multiply[e, x]]], n]]]"]),
            (13, ["Add[b, Multiply[Multiply[2, c], Power[Sin[Add[d, Multiply[e, x]]], n]]]"]),
            (14, ["Add[b, Multiply[Multiply[2, c], Power[Cos[Add[d, Multiply[e, x]]], n]]]"]),
            (19, ["Add[b, Multiply[Multiply[2, c], Power[Sin[Add[d, Multiply[e, x]]], n]]]"]),
            (20, ["Add[b, Multiply[Multiply[2, c], Power[Cos[Add[d, Multiply[e, x]]], n]]]"]),
            (25, ["Add[b, Multiply[Multiply[2, c], Power[Sin[Add[d, Multiply[e, x]]], n]]]"]),
            (26, ["Add[b, Multiply[Multiply[2, c], Power[Cos[Add[d, Multiply[e, x]]], n]]]"]),
            (31, ["Add[b, Multiply[Multiply[2, c], Sin[Add[d, Multiply[e, x]]]]]"]),
            (32, ["Add[b, Multiply[Multiply[2, c], Cos[Add[d, Multiply[e, x]]]]]"]),
        )),
        ("rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p", _NO_POWER, (
            (3, ["Add[b, Multiply[Multiply[2, c], Power[Tan[Add[d, Multiply[e, x]]], n]]]"]),
            (4, ["Add[b, Multiply[Multiply[2, c], Power[Cot[Add[d, Multiply[e, x]]], n]]]"]),
            (11, ["Add[b, Multiply[Multiply[2, c], Power[Tan[Add[d, Multiply[e, x]]], n]]]"]),
            (12, ["Add[b, Multiply[Multiply[2, c], Power[Cot[Add[d, Multiply[e, x]]], n]]]"]),
            (17, ["Add[b, Multiply[Multiply[2, c], Power[Tan[Add[d, Multiply[e, x]]], n]]]"]),
            (18, ["Add[b, Multiply[Multiply[2, c], Power[Cot[Add[d, Multiply[e, x]]], n]]]"]),
            (21, ["Add[b, Multiply[Multiply[2, c], Tan[Add[d, Multiply[e, x]]]]]"]),
            (22, ["Add[b, Multiply[Multiply[2, c], Cot[Add[d, Multiply[e, x]]]]]"]),
        )),
        ("rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p", _NO_POWER, (
            (3, ["Add[b, Multiply[Multiply[2, c], Power[Sec[Add[d, Multiply[e, x]]], n]]]"]),
            (4, ["Add[b, Multiply[Multiply[2, c], Power[Csc[Add[d, Multiply[e, x]]], n]]]"]),
            (7, ["Add[b, Multiply[Multiply[2, c], Power[Sec[Add[d, Multiply[e, x]]], n]]]"]),
            (8, ["Add[b, Multiply[Multiply[2, c], Power[Csc[Add[d, Multiply[e, x]]], n]]]"]),
            (13, ["Add[b, Multiply[Multiply[2, c], Sec[Add[d, Multiply[e, x]]]]]"]),
            (14, ["Add[b, Multiply[Multiply[2, c], Csc[Add[d, Multiply[e, x]]]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q", _NO_POWER, (
            (43, ["Add[1, Multiply[Multiply[d, Power[c, -1]], Power[x, 2]]]"]),
            (48, ["Add[1, Multiply[Multiply[b, Power[a, -1]], Power[x, 2]]]"]),
            (57, ["x", "Add[d, Multiply[c, Power[x, n]]]"]),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m", _NO_POWER, (
            (4, ["Add[f, Multiply[g, x]]"]),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m", _NO_POWER, (
            (3, ["Add[f, Multiply[g, x]]"]),
        )),
        ("rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p", _NO_POWER, (
            (16, ["Add[1, Multiply[Multiply[g, Power[f, -1]], Power[x, 2]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions", _NO_POWER, (
            (16, ["Add[Add[a, Multiply[b, x]], Multiply[c, Power[x, 2]]]"]),
            (17, ["Add[a, Multiply[c, Power[x, 2]]]"]),
            (18, ["Add[Add[a, Multiply[b, x]], Multiply[c, Power[x, 2]]]"]),
            (19, ["Add[a, Multiply[c, Power[x, 2]]]"]),
            (47, ["x"]),
        )),
        ("rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p", _NO_POWER, (
            (22, ["Add[1, Multiply[Power[c, 2], Power[x, 2]]]"]),
            (36, ["Add[1, Multiply[Power[c, 2], Power[x, 2]]]"]),
            (88, ["Add[1, Multiply[Power[c, 2], Power[x, 2]]]"]),
            (100, ["Add[1, Multiply[Power[c, 2], Power[x, 2]]]"]),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m", _NO_POWER, (
            (3, ["Add[c, Multiply[d, x]]"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p", _NO_POWER, (
            (31, ["Add[1, Multiply[Multiply[d, x], Power[c, -1]]]", "Multiply[Add[c, Multiply[Multiply[-1, d], x]], Power[c, -1]]", "Add[Multiply[a, Power[c, -1]], Multiply[Multiply[b, x], Power[d, -1]]]"]),
            (32, ["Add[1, Multiply[Multiply[d, x], Power[c, -1]]]", "Add[Multiply[a, Power[c, -1]], Multiply[Multiply[b, x], Power[d, -1]]]"]),
            (59, ["Add[Multiply[-1, a], Multiply[Multiply[-1, b], Power[x, 2]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p", _NO_POWER, (
            (135, ["Add[1, Multiply[Multiply[d, x], Power[c, -1]]]", "Add[1, Multiply[Multiply[Multiply[-1, d], x], Power[c, -1]]]"]),
            (136, ["Add[c, Multiply[d, x]]", "Add[Multiply[a, Power[c, -1]], Multiply[Multiply[b, x], Power[d, -1]]]"]),
            (148, ["Add[Multiply[-1, a], Multiply[Multiply[-1, b], Power[x, 2]]]"]),
            (170, ["Add[1, Multiply[Multiply[b, Power[x, 2]], Power[a, -1]]]"]),
        )),
        ("rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p", _NO_POWER, (
            (13, ["Add[1, Multiply[Multiply[e, Power[d, -1]], Power[x, 2]]]"]),
        )),
        ("rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p", _NO_POWER, (
            (42, ["Add[1, Multiply[Multiply[-1, Power[c, 2]], Power[x, 2]]]"]),
            (56, ["Add[1, Multiply[Multiply[-1, Power[c, 2]], Power[x, 2]]]"]),
            (108, ["Add[1, Multiply[Multiply[-1, Power[c, 2]], Power[x, 2]]]"]),
            (120, ["Add[1, Multiply[Multiply[-1, Power[c, 2]], Power[x, 2]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p", _NO_POWER, (
            (13, ["Add[Multiply[Multiply[Multiply[-1, c], x], Power[b, -1]], Multiply[Multiply[Multiply[-1, Power[c, 2]], Power[x, 2]], Power[Power[b, 2], -1]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (a+b x+c x^2)^p (d+e x+f x^2)^q", _NO_POWER, (
            (2, ["Add[Add[d, Multiply[e, x]], Multiply[f, Power[x, 2]]]"]),
        )),
        ("rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n", _NO_POWER, (
            (22, ["Add[Multiply[a, Power[Add[a, b], -1]], Multiply[Multiply[b, Power[Add[a, b], -1]], Sin[Add[c, Multiply[d, x]]]]]"]),
            (26, ["Add[Multiply[a, Power[Add[a, b], -1]], Multiply[Multiply[b, Power[Add[a, b], -1]], Sin[Add[c, Multiply[d, x]]]]]"]),
        )),
        ("rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n", _NO_POWER, (
            (12, ["Cos[Add[e, Multiply[f, x]]]", "Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]"]),
            (74, ["Add[Multiply[c, Power[Add[c, d], -1]], Multiply[Multiply[d, Power[Add[c, d], -1]], Sin[Add[e, Multiply[f, x]]]]]"]),
            (77, ["Multiply[Multiply[-1, b], Sin[Add[e, Multiply[f, x]]]]"]),
            (79, ["Add[Multiply[-1, c], Multiply[Multiply[-1, d], Sin[Add[e, Multiply[f, x]]]]]"]),
            (84, ["Multiply[Multiply[-1, d], Sin[Add[e, Multiply[f, x]]]]"]),
            (86, ["Add[Multiply[-1, a], Multiply[Multiply[-1, b], Sin[Add[e, Multiply[f, x]]]]]"]),
            (98, ["Sin[Add[e, Multiply[f, x]]]", "Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]]"]),
            (99, ["Cos[Add[e, Multiply[f, x]]]", "Add[d, Multiply[c, Cos[Add[e, Multiply[f, x]]]]]"]),
        )),
        ("rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin)", _NO_POWER, (
            (30, ["Multiply[Multiply[-1, b], Sin[Add[e, Multiply[f, x]]]]"]),
            (32, ["Add[Multiply[-1, c], Multiply[Multiply[-1, d], Sin[Add[e, Multiply[f, x]]]]]"]),
        )),
        ("rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p", _NO_POWER, (
            (9, ["Add[1, Multiply[Multiply[b, Power[Sin[Add[e, Multiply[f, x]]], 2]], Power[a, -1]]]"]),
            (13, ["Add[1, Multiply[Multiply[b, Power[Sin[Add[e, Multiply[f, x]]], 2]], Power[a, -1]]]"]),
        )),
        ("rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n", _NO_POWER, (
            (21, ["Multiply[g, Cos[Add[e, Multiply[f, x]]]]", "Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]"]),
            (74, ["Sin[Add[e, Multiply[f, x]]]"]),
            (75, ["Cos[Add[e, Multiply[f, x]]]"]),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m", _NO_POWER, (
            (29, ["x"]),
            (34, ["Multiply[a, x]"]),
            (35, ["Multiply[a, x]"]),
            (36, ["Multiply[a, x]"]),
            (38, ["x"]),
            (39, ["x"]),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m", _NO_POWER, (
            (80, ["x", "Add[d, Multiply[c, Power[x, n]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p", _NO_POWER, (
            (12, ["x", "Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, j]]]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p", _NO_POWER, (
            (16, ["x", "Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]]]"]),
        )),
        ("rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p", _NO_POWER, (
            (12, ["x"]),
        )),
        ("rubi:9 Miscellaneous/9.1 Integrand simplification rules", _NO_POWER, (
            (14, ["x"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.6 (g x)^m (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r", _NO_POWER, (
            (2, ["x"]),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m", _NO_POWER, (
            (73, ["x", "Add[d, Multiply[c, Power[x, n]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p", _NO_POWER, (
            (20, ["x", "Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, j]]]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q", _NO_POWER, (
            (9, ["x", "Add[a, Multiply[b, Power[x, n]]]"]),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m", _NO_POWER, (
            (95, ["x"]),
        )),
        ("rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent", _NO_POWER, (
            (10, ["x", "Add[1, Multiply[c, x, Power[d, -1]]]"]),
            (34, ["x", "Add[1, Multiply[Power[a, 2], Power[x, 2]]]"]),
            (49, ["x", "Add[1, Multiply[c, Power[Multiply[d, x], -1]]]"]),
            (52, ["Add[1, Multiply[d, Power[Multiply[c, x], -1]]]"]),
            (54, ["Add[1, Multiply[d, Power[Multiply[c, x], -1]]]"]),
            (64, ["x", "Add[1, Multiply[1, Power[Multiply[Power[a, 2], Power[x, 2]], -1]]]"]),
            (69, ["Add[1, Multiply[1, Power[Multiply[Power[a, 2], Power[x, 2]], -1]]]"]),
        )),
        ("rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent", _NO_POWER, (
            (12, ["x", "Add[1, Multiply[Multiply[c, x], Power[d, -1]]]"]),
            (37, ["x", "Add[1, Multiply[Multiply[-1, a], x]]", "Add[1, Multiply[a, x]]"]),
            (38, ["x", "Add[1, Multiply[Multiply[c, Power[x, 2]], Power[d, -1]]]"]),
            (54, ["x", "Add[1, Multiply[c, Power[Multiply[d, x], -1]]]"]),
            (70, ["x", "Add[1, Multiply[Multiply[-1, 1], Power[Multiply[Power[a, 2], Power[x, 2]], -1]]]"]),
            (77, ["Add[Add[-1, Multiply[a, c]], Multiply[Multiply[b, c], x]]"]),
            (79, ["Add[Add[-1, Multiply[a, c]], Multiply[Multiply[b, c], x]]"]),
            (80, ["Add[Add[-1, a], Multiply[b, x]]", "Add[Add[1, Multiply[-1, a]], Multiply[Multiply[-1, b], x]]"]),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m", _NO_POWER, (
            (39, ["x", "Add[1, Multiply[Multiply[-1, Power[a, 2]], Power[x, 2]]]"]),
            (40, ["x", "Add[1, Multiply[Multiply[-1, Power[a, 2]], Power[x, 2]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions", _NO_POWER, (
            (105, ["x", "Add[c, Multiply[Multiply[-1, d], Power[x, n]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p", _NO_POWER, (
            (6, ["x"]),
            (11, ["x"]),
            (13, ["x"]),
            (17, ["Add[Multiply[a1, a2], Multiply[Multiply[b1, b2], Power[x, Multiply[2, n]]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p", _NO_POWER, (
            (2, ["x"]),
            (3, ["x"]),
            (5, ["x"]),
            (6, ["x"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.1 (a x^q+b x^n+c x^(2 n-q))^p", _NO_POWER, (
            (3, ["x", "Add[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]"]),
            (5, ["x", "Add[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]"]),
            (8, ["x", "Add[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p", _NO_POWER, (
            (4, ["x", "Add[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]"]),
            (20, ["x", "Add[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p", _NO_POWER, (
            (9, ["x", "Add[Add[a, Multiply[b, Power[x, Add[k, Multiply[-1, j]]]]], Multiply[c, Power[x, Multiply[2, Add[k, Multiply[-1, j]]]]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p", _NO_POWER, (
            (5, ["Add[Multiply[3, a], Multiply[Multiply[-1, b], x]]", "Add[Multiply[3, a], Multiply[Multiply[2, b], x]]"]),
        )),
        ("rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p", _NO_POWER, (
            (2, ["Add[Multiply[3, a], Multiply[Multiply[-1, b], x]]", "Add[Multiply[3, a], Multiply[Multiply[2, b], x]]"]),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m", _NO_POWER, (
            (9, ["Add[A, Multiply[B, Power[x, 2]]]", "Add[Multiply[a, Power[A, -1]], Multiply[Multiply[c, Power[x, 2]], Power[B, -1]]]"]),
            (10, ["Add[A, Multiply[B, Power[x, 2]]]", "Add[Multiply[a, Power[A, -1]], Multiply[Multiply[c, Power[x, 2]], Power[B, -1]]]"]),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m", _NO_POWER, (
            (13, ["Add[b, Multiply[c, Power[x, 2]]]", "Multiply[d, x]"]),
            (43, ["Add[1, Multiply[Multiply[Multiply[2, c], Power[x, 2]], Power[Add[b, Rt[Add[Power[b, 2], Multiply[Multiply[Multiply[-1, 4], a], c]], 2]], -1]]]", "Add[1, Multiply[Multiply[Multiply[2, c], Power[x, 2]], Power[Add[b, Multiply[-1, Rt[Add[Power[b, 2], Multiply[Multiply[Multiply[-1, 4], a], c]], 2]]], -1]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p", _NO_POWER, (
            (3, ["x"]),
        )),
        ("rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions", _NO_POWER, (
            (1, ["Add[a, Multiply[b, x]]"]),
            (2, ["Add[a, Multiply[b, x]]"]),
            (3, ["Add[a, Multiply[b, Power[x, n]]]"]),
            (4, ["Add[1, Multiply[Multiply[b, Power[x, n]], Power[a, -1]]]"]),
            (13, ["Add[a, Multiply[b, Power[x, n]]]", "Add[c, Multiply[d, Power[x, n]]]"]),
            (23, ["Add[a, Multiply[b, Power[x, n]]]", "Add[c, Multiply[d, Power[x, n]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q", _NO_POWER, (
            (44, ["Add[a, Multiply[b, x]]", "Add[c, Multiply[d, x]]", "Add[e, Multiply[f, x]]", "Add[g, Multiply[h, x]]"]),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m", _NO_POWER, (
            (18, ["Add[a, Multiply[Multiply[-1, b], Power[x, n]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.5 P(x) (a+b x)^m (c+d x)^n", _NO_POWER, (
            (2, ["Add[Multiply[a, c], Multiply[Multiply[b, d], Power[x, 2]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.6 P(x) (a+b x)^m (c+d x)^n (e+f x)^p", _NO_POWER, (
            (2, ["Add[Multiply[a, c], Multiply[Multiply[b, d], Power[x, 2]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p", _NO_POWER, (
            (15, ["Add[Multiply[a1, a2], Multiply[Multiply[b1, b2], Power[x, Multiply[2, n]]]]"]),
        )),
        ("rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p", _NO_POWER, (
            (19, ["Add[Add[Add[Power[c, 3], Multiply[Multiply[Multiply[Multiply[-1, 4], b], c], d]], Multiply[Multiply[9, a], Power[d, 2]]], Multiply[Multiply[d, Add[Power[c, 2], Multiply[Multiply[Multiply[-1, 3], b], d]]], x]]", "Add[Add[Multiply[b, c], Multiply[Multiply[Multiply[-1, 9], a], d]], Multiply[Multiply[2, Add[Power[c, 2], Multiply[Multiply[Multiply[-1, 3], b], d]]], x]]"]),
        )),
        ("rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n", _NO_POWER, (
            (11, ["Sin[Add[Multiply[2, e], Multiply[Multiply[2, f], x]]]"]),
        )),
        ("rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n", _NO_POWER, (
            (24, ["Cos[Add[e, Multiply[f, x]]]", "Sin[Add[e, Multiply[f, x]]]"]),
            (25, ["Cos[Add[e, Multiply[f, x]]]", "Sin[Add[e, Multiply[f, x]]]"]),
            (26, ["Multiply[b, Sin[Add[e, Multiply[f, x]]]]"]),
        )),
        ("rubi:4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m", _NO_POWER, (
            (24, ["Cos[Add[e, Multiply[f, x]]]", "Sin[Add[e, Multiply[f, x]]]"]),
            (25, ["Cos[Add[e, Multiply[f, x]]]", "Sin[Add[e, Multiply[f, x]]]"]),
        )),
        ("rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n", _NO_POWER, (
            (31, ["Csc[Add[e, Multiply[f, x]]]"]),
            (37, ["Sin[Add[e, Multiply[f, x]]]"]),
            (38, ["Multiply[g, Csc[Add[e, Multiply[f, x]]]]", "Add[b, Multiply[a, Csc[Add[e, Multiply[f, x]]]]]"]),
        )),
        ("rubi:4 Trig functions/4.3 Tangent/4.3.2.3 (g tan)^p (a+b tan)^m (c+d tan)^n", _NO_POWER, (
            (7, ["Cot[Add[e, Multiply[f, x]]]"]),
        )),
        ("rubi:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m", _NO_POWER, (
            (5, ["Sin[Add[e, Multiply[f, x]]]", "Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]]"]),
        )),
        ("rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n", _NO_POWER, (
            (40, ["Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]]", "Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]]"]),
            (41, ["Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]]", "Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]]"]),
        )),
        ("rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p", _NO_POWER, (
            (9, ["Add[1, Multiply[-1, 1, Power[Multiply[Power[E, Multiply[2, a, d]], Power[x, Multiply[2, b, d]]], -1]]]", "x"]),
            (10, ["Add[1, Multiply[1, Power[Multiply[Power[E, Multiply[2, a, d]], Power[x, Multiply[2, b, d]]], -1]]]", "x"]),
            (19, ["Add[1, Multiply[-1, 1, Power[Multiply[Power[E, Multiply[2, a, d]], Power[x, Multiply[2, b, d]]], -1]]]", "x"]),
            (20, ["Add[1, Multiply[1, Power[Multiply[Power[E, Multiply[2, a, d]], Power[x, Multiply[2, b, d]]], -1]]]", "x"]),
            (37, ["Add[1, Multiply[Power[E, Multiply[-2, a, d]], Power[x, Multiply[-2, b, d]]]]", "x"]),
            (38, ["Add[1, Multiply[-1, Power[E, Multiply[-2, a, d]], Power[x, Multiply[-2, b, d]]]]", "x"]),
            (43, ["Add[1, Multiply[Power[E, Multiply[-2, a, d]], Power[x, Multiply[-2, b, d]]]]", "x"]),
            (44, ["Add[1, Multiply[-1, Power[E, Multiply[-2, a, d]], Power[x, Multiply[-2, b, d]]]]", "x"]),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p", _FIXED_POWER, (
            (9, ["Add[1, Multiply[Multiply[b, Power[x, 2]], Power[a, -1]]]"]),
            (27, ["Add[1, Multiply[Multiply[b, Power[x, 2]], Power[a, -1]]]"]),
            (31, ["Add[1, Multiply[Multiply[b, Power[x, 2]], Power[a, -1]]]"]),
        )),
        ("rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n", _NO_POWER, (
            (46, ["Multiply[d, Sec[Add[e, Multiply[f, x]]]]"]),
        )),
    ) for n, cuts in rules},
    # end of the locally constant factors
    **{f"rubi:{path}:{i}": ([], _pi_two(k, n), _PI + _PI_ROOTS + "The result also contains the roots of the first two.", _PI_KEPT)
       for path, i, k, n in ((_4522, 33, _CSC, "d"), (_4123, 18, _SINE, "c"), (_4521, 34, _CSC, "c"), (_4121, 78, _SINE, "d"))},
    **{f"rubi:{path}:{i}": ([], [f"Multiply[-1, Power[{_COT}, 2]]", _over(_lin(p, q, _CSC), "Add[a, b]"),
                                  _over(_lin(r, s, _CSC), "Add[c, d]")],
                             _PI + "The last two terms listed are 1 - m sin(phi)^2 and 1 - n sin(phi)^2. The result also contains "
                             "√(-cot(e + f x)^2), and -cot(e + f x)^2 is the first.", _PI_KEPT)
       for path, i, p, q, r, s in ((_4522, 24, *"abcd"), (_4123, 10, *"badc"))},
    f"rubi:{_4121}:75": ([], [
        f"Add[1, {_CSC}]", f"Add[1, Multiply[-1, {_CSC}]]",
        _over(f"Multiply[c, Add[1, Multiply[-1, {_CSC}]]]", "Add[c, d]"),
        _over(f"Multiply[c, Add[1, {_CSC}]]", "Add[c, Multiply[-1, d]]"), _over(f"Multiply[-1, c, {_CSC}]", "d")],
        _PI + "The last three terms listed are 1 - sin(phi)^2, 1 - m sin(phi)^2, and 1 - n sin(phi)^2. The result also contains "
        "the roots of the first two terms listed.", _PI_KEPT),
    f"rubi:{_4121}:76": ([], [
        _over(f"Multiply[c, Add[1, Multiply[-1, {_CSC}]]]", "Add[c, d]"),
        _over(f"Multiply[c, Add[1, {_CSC}]]", "Add[c, Multiply[-1, d]]"), _over(f"Multiply[-1, c, {_CSC}]", "d")],
        _PI + _PI_ROOTS + "The result also contains the roots of the first two.", _PI_KEPT),
    f"rubi:{_4511}:14": ([], [
        _over(f"Multiply[-1, b, Add[1, Multiply[-1, {_CSC_CX}]]]", _lin("a", "b", _CSC_CX)),
        _over(f"Multiply[b, Add[1, {_CSC_CX}]]", _lin("a", "b", _CSC_CX)),
        _over(f"Multiply[b, {_CSC_CX}]", _lin("a", "b", _CSC_CX))],
        _PI + _PI_ROOTS + "The result also contains the roots of the first two.", _PI_KEPT),
    f"rubi:{_4511}:18": ([], [
        _over(f"Multiply[b, Add[1, Multiply[-1, {_CSC_CX}]]]", "Add[a, b]"),
        _over(f"Multiply[-1, b, Add[1, {_CSC_CX}]]", "Add[a, Multiply[-1, b]]"), _over(f"Multiply[-1, b, {_CSC_CX}]", "a")],
        _PI + _PI_ROOTS + "The result also contains the roots of the first two.", _PI_KEPT),
    f"rubi:{_1213}:161": ([], _pi_quadratic("Add[b, #]", "Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]"),
                         _PI + "The last three terms listed are 1 - sin(phi)^2, 1 - m sin(phi)^2, and 1 - n sin(phi)^2 as quotients. "
                         "The result also contains the roots of the first three.", _PI_KEPT),
    f"rubi:{_1129}:162": ([], _pi_quadratic("#", "Rt[Multiply[-4, a, c], 2]"),
                         _PI + "The last three terms listed are 1 - sin(phi)^2, 1 - m sin(phi)^2, and 1 - n sin(phi)^2 as quotients. "
                         "The result also contains the roots of the first three.", _PI_KEPT),
    **{rule: ([], _pi_quartic(b), _PI + f"With S = {w}, the terms 1 - m sin(phi)^2 and 1 - n sin(phi)^2 are S/(a (1 + B x^2/A)^2) and "
              "(d + e x^2) (a e + c d x^2)/(a d e (1 + B x^2/A)^2), and the result also contains the root of the first one. The "
              f"arctan in phi jumps where 1 + B x^2/A is a negative real number, and the {g} in the result where "
              "(d + e x^2) (a e + c d x^2)/(d e S) is one.", _PI_KEPT + _PI_AXIS)
       for rule, b, w, g in (
           *((f"rubi@{RELEASE}:{_1227}.m:{n}", "Multiply[b, Power[x, 2]], ", "a + b x^2 + c x^4", g)
             for n, g in ((13, "arctan"), (15, "arctanh"))),
           *((f"rubi@{RELEASE}:{_1227}.m:{n}", "", "a + c x^4", g) for n, g in ((14, "arctan"), (16, "arctanh"))),
           (f"rubi:{_1227}:31", "Multiply[b, Power[x, 2]], ", "a + b x^2 + c x^4", "arctan"),
           (f"rubi:{_1227}:32", "", "a + c x^4", "arctan"))},
    f"rubi:{_1135}:17": ([], [_over(_ABX2, "a")], _PI + "The first of these terms is (a + b x^2)/a.", _PI_KEPT),
    f"rubi:{_1135}:19": ([], [
        "Add[1, Multiply[d, Power[c, -1], Power[x, 2]]]", _over(f"Multiply[c, {_ABX2}]", f"Multiply[a, {_CDX2}]"),
        _over(f"Multiply[c, {_EFX2}]", f"Multiply[e, {_CDX2}]")],
        _PI + "These terms are c (a + b x^2)/(a (c + d x^2)) and c (e + f x^2)/(e (c + d x^2)), and the result also contains the "
        "root of the second one. The arctan in the result jumps where 1 + d x^2/c is a negative real number.", _PI_KEPT),
    f"rubi:{_1223}:98": ([], [_over("Add[d, Multiply[e, Power[x, 2]]]", "d")],
                         _PI + "The first of these terms is (d + e x^2)/d.", _PI_KEPT),
    **{f"rubi:{_4121}:{n}": ([], [_over(_ABSIN, s)], _PI + f"The first of these terms is (a + b sin(e + f x))/({w}).",
                             _PI_KEPT + _PI_AXIS)
       for n, s, w in ((72, "Add[a, b]", "a + b"), (73, "Add[a, Multiply[-1, b]]", "a - b"))},
    **{f"rubi:{_1112}:{n}": ([], [f"Multiply[k[a, b], {_ABX}]"],
                             "the result contains ln(k (a + b x)), which is not continuous where its "
                             "argument is a negative real number.", " The integrand is continuous there.")
       for n in (34, 35, 36, 37)},
    **{f"rubi:9 Miscellaneous/9.2 Piecewise linear functions:{n}": ([], [
        "Multiply[D[v, x], u, Power[Add[Multiply[D[v, x], u], Multiply[-1, D[u, x], v]], -1]]"],
        f"{f}(z) with {w} = b u/(b u - a v) in the result, for a = u' and b = v', is not continuous where this is "
        "a negative real number.", " There v is a negative real number, so √v and the integrand jump too.")
       for n, f, w in ((5, "arctan", "1 + z^2"), (6, "arctanh", "1 - z^2"))},
    **{f"rubi:9 Miscellaneous/9.2 Piecewise linear functions:{n}": ([], [
        "Add[1, Multiply[-1, D[v, x], u, Power[Multiply[D[u, x], v], -1]]]"],
        f"{f}(z) with {w} = 1 - b u/(a v) in the result, for a = u' and b = v', is not continuous where this is "
        "a negative real number.", " The integrand can be continuous there.")
       for n, f, w in ((9, "arctanh", "1 - z^2"), (10, "arctan", "1 + z^2"))},
    **{rule: ([], ["Multiply[Power[c, 2], Power[x, 2]]"],
              "the result contains √(c^2 x^2), which has no value where c^2 x^2 is a negative real number.", _NO_ROOT)
       for rule in (*(f"rubi:{_551}:{n}" for n in (21, 22, 31, 32, 33, 34)),
                    *(f"rubi@{RELEASE}:{_551}.m:{n}" for n in (15, 16, 25, 26)))},
    **{f"rubi:{section}:{n}": ([], ["Add[e, Multiply[d, Power[Power[x, 2], -1]]]"],
                               "the result contains √(e + d/x^2), which has no value where e + d/x^2 is a negative real number.",
                               _NO_ROOT) for section in (_551, _751) for n in (19, 20, 27, 28)},
    **{f"rubi:{_534}:{n}": ([], ["Add[1, Multiply[Power[c, 2], Power[x, 2]]]"],
                            "the result contains √(1 + c^2 x^2), which has no value where 1 + c^2 x^2 is a negative real number.",
                            _NO_ROOT) for n in (21, 87)},
    f"rubi:{_534}:25": ([], ["Add[1, Power[Multiply[c, x], 2]]"], _ARCTAN_CUT, _JUMPS_BY_PI),
    "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:1": (
        [], ["Add[a, Multiply[b, Asinh[Multiply[c, x]]]]"], _LN_OF_INVERSE.format("a + b arcsinh(c x)"), _LN_JUMP),
    **{f"rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n:{n}": (
        [], ["Add[a, Multiply[b, Acosh[Multiply[c, x]]]]"], _LN_OF_INVERSE.format("a + b arccosh(c x)"), _LN_JUMP)
       for n in (2, 3)},
    f"rubi:{_513}:1": ([], ["Add[a, Multiply[b, Asin[Multiply[c, x]]]]"], _LN_OF_INVERSE.format("a + b arcsin(c x)"), _LN_JUMP),
    **{f"rubi:{_534}:{n}": ([], [f"Multiply[k[a, b, c], Add[a, Multiply[b, Atan[{w}]]]]", f"Add[1, Power[{w}, 2]]"],
                            _ARCTAN_LN_CUT, _LN_JUMP + _JUMPS_BY_PI) for n, w in ((13, _CX), (14, _CX_INVERSE))},
    f"rubi:{_534}:125": ([], [*(f"Add[a, Multiply[b, Atan[{w}]]]" for w in (_CX, _CX_INVERSE)),
                              *(f"Add[1, Power[{w}, 2]]" for w in (_CX, _CX_INVERSE))],
                         _ARCTAN_LN_CUT, _LN_JUMP + _JUMPS_BY_PI),
    **{f"rubi:{_537}:{n}": ([], [t, f"Add[1, Power[{w}, 2]]"], _ARCTAN_LN_CUT, _LN_JUMP + _JUMPS_BY_PI) for n, t, w in (
        (15, "x", _OVER_ROOT), (16, "x", f"Power[{_OVER_ROOT}, -1]"), (19, f"Atan[{_OVER_ROOT}]", _OVER_ROOT),
        (20, f"Atan[Power[{_OVER_ROOT}, -1]]", f"Power[{_OVER_ROOT}, -1]"))},
    **{rule: ([], ["Add[d, Multiply[e, x]]", f"Add[1, Power[{w}, 2]]"], _ARCTAN_LN_CUT, _LN_JUMP + _JUMPS_BY_PI)
       for rule, w in ((f"rubi:{_533}:13", _CXN), (f"rubi@{RELEASE}:{_533}.m:13", _CXN), (f"rubi:{_533}:14", f"Power[{_CXN}, -1]"))},
    **{f"rubi:{path}:{n}": ([], [f"Add[1, Power[{w}, 2]]"], _ARCTAN_CUT, _JUMPS_BY_PI) for path, n, w in (
        (_534, 99, "Multiply[c, x]"), (_534, 101, "Power[Multiply[c, x], -1]"),
        (_534, 102, "Power[Multiply[c, x], -1]"),
        (f"{_5_3}5.3.6 Exponentials of inverse tangent", 62, "Power[Multiply[a, x], -1]"))},
    "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:17":
        ([], ["x"], _LN_X),
    **{rule: ([], ["Multiply[-1, Power[c, 2], Power[x, 2]]"],
              "the result contains √(-c^2 x^2), which has no value where c x is a real number other than 0.",
              _NO_ROOT + " For real c and x this is everywhere, so over ℝ the formula as RUBI writes it has no value.")
       for rule in (*(f"rubi:{_751}:{n}" for n in (22, 32, 34)),
                    *(f"rubi@{RELEASE}:{_751}.m:{n}" for n in (16, 26)))},
    f"rubi@{RELEASE}:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p.m:4":
        ([], ["Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]"],
         "the result contains the root of a + b x^(n - q) + c x^(2 (n - q)), which has no value where this term is a "
         "negative real number.", _NO_ROOT),
    "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:15": (
        [], ["Multiply[Add[u0, Multiply[u1, x]], Power[Add[v0, Multiply[v1, x]], -1]]"],
        "the new integral contains (u/v)^n, which has no value where u/v is a negative real number, unless n is an "
        "integer.", " The integrand has a value there."),
    "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:50": (
        [], ["Add[e, Multiply[f, x]]"],
        "the new integral contains (e + f x)^(m n), which has no value where e + f x is a negative real number, unless "
        "m n is an integer.", " The integrand can have a value there. Over ℝ these points are an interval, and the variant "
        "for ℝ has a condition on m and n instead."),
    "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:42": (
        [], ["Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]]]"],
        "the result and the new integral contain powers of a + b x^(s - r), which have no value where this term is a "
        "negative real number, unless m is an integer.", " The integrand has a value there."),
    **{rule: ([], cuts, _ARCTAN_BODY, _INTEGRAND_JUMPS) for cuts, rules in _ARCTAN_BODIES for rule in rules},
    **{f"rubi:{_537}:{n}": ([], [f"Add[1, Multiply[-1, ImaginaryI, {z}]]"], _ARCTAN_AS_LOGS, _ARCTAN_AS_LOGS_NOTE) for ns, z in (
        ((3,), "Add[a, Multiply[b, Power[x, n]]]"), ((4,), "Power[Add[a, Multiply[b, Power[x, n]]], -1]"),
        ((7, 9), f"Add[a, Multiply[b, {_F_POWER}]]"), ((8, 10), f"Power[Add[a, Multiply[b, {_F_POWER}]], -1]"),
        ((71,), "Add[v0, Multiply[v1, x]]")) for n in ns},
    **{f"rubi:{_534}:{n}": ([], [f"Add[1, Multiply[-1, ImaginaryI, {z}]]"], _ARCTAN_AS_LOGS, _ARCTAN_AS_LOGS_NOTE) for n, z in (
        (39, _CX), (40, _CX_INVERSE), (128, "Multiply[a, x]"), (129, "Power[Multiply[a, x], -1]"), (130, _CXN),
        (131, f"Power[{_CXN}, -1]"))},
    **{f"rubi:{path}:{n}": ([], [f"Add[1, Multiply[-1, ImaginaryI, {z}]]"], _ARCTAN_AS_LOGS, _ARCTAN_AS_LOGS_NOTE) for path, n, z in (
        (_532, 11, _CXN), (_532, 12, f"Power[{_CXN}, -1]"), (f"{_5_3}5.3.1 (a+b arctan(c x^n))^p", 3, _CXN),
        (f"{_5_3}5.3.1 (a+b arctan(c x^n))^p", 4, f"Power[{_CXN}, -1]"),
        (f"{_5_3}5.3.5 u (a+b arctan(c+d x))^p", 13, _ABX), (f"{_5_3}5.3.5 u (a+b arctan(c+d x))^p", 14, f"Power[{_ABX}, -1]"))},
    **{f"rubi:{_532}:{n}": ([], ["x", f"Add[1, Multiply[-1, ImaginaryI, {z}]]"],
                            "the result contains a ln(x), which jumps by 2 pi i a where x is a negative real number; and " + _ARCTAN_AS_LOGS,
                            _ARCTAN_AS_LOGS_NOTE + " The first exclusion is needed only for a ≠ 0.") for n, z in ((1, _CX), (2, _CX_INVERSE))},
    **{f"rubi:{_532}:{n}": ([], [square, cut],
                            f"arctan(z) has a value where 1 + z^2 is a negative real number, but it is not continuous there; and the result "
                            f"contains arctanh({y}), which has no value where {z} is a negative real number, although the integrand has a "
                            "value there.", _JUMPS_BY_PI) for n, square, cut, y, z in (
        (3, _SQUARE, "Multiply[ImaginaryI, c, x]", "1 - 2/(1 + i c x)", "i c x"),
        (4, _SQUARE_INVERSE, "Multiply[-1, ImaginaryI, c, x]", "1/(1 - 2/(1 + i c x))", "-i c x"))},
    **{rule: ([], [f"Add[1, Power[{w}, 2]]"], _ARCTAN_CUT, _JUMPS_BY_PI) for rule, w in (
        (f"rubi@{RELEASE}:{_532}.m:7", _CXN), (f"rubi@{RELEASE}:{_532}.m:8", f"Power[{_CXN}, -1]"),
        (f"rubi@{RELEASE}:{_5_3}5.3.1 (a+b arctan(c x^n))^p.m:1", _CXN),
        (f"rubi@{RELEASE}:{_5_3}5.3.1 (a+b arctan(c x^n))^p.m:2", f"Power[{_CXN}, -1]"))},
    **{rule: ([], ["Add[Multiply[Power[b, 2], d], Multiply[Power[a, 2], Power[x, 2]], Multiply[2, a, b, Sqrt[Add[c, Multiply[d, Power[x, 2]]]]]]"],
              "the result contains the square root of b^2 d + a^2 x^2 + 2 a b √(c + d x^2), which has no value where this is a negative "
              "real number.", _NO_ROOT) for rule in (f"rubi@{RELEASE}:{_516}.m:36", f"rubi:{_516}:37")},
    **{f"rubi:{_551}:{n}": ([], [f"Add[1, Multiply[{f}Add[e, {s}Sqrt[Add[Multiply[-1, Power[c, 2], Power[d, 2]], Power[e, 2]]]{q}], "
                                 f"Power[E, Multiply[ImaginaryI, {g}[Multiply[c, x]]]], Power[Multiply[c, d], -1]]]"
                                 for s, q in (("Multiply[-1, ", "]"), ("", ""))]
                            + [f"Add[1, {h}Power[E, Multiply[2, ImaginaryI, {g}[Multiply[c, x]]]]{k}]"],
                            "the result contains three logarithms, which are not continuous where their arguments are negative real numbers, "
                            "although the integrand has a value there.", _LN_JUMP) for n, f, g, h, k in (
        (11, "", "Asec", "", ""), (12, "Multiply[-1, ImaginaryI], ", "Acsc", "Multiply[-1, ", "]"))},
    f"rubi:{_533}:1": ([], [_SQUARE], _ARCTAN_CUT, _JUMPS_BY_PI + " The logarithm in the result has no other jump: where its argument "
                       "is a negative real number, c x is on the cut of the arctangent."),
    f"rubi:{_533}:2": ([], ["Multiply[2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]", _SQUARE_INVERSE], _ARCTAN_LN_CUT,
                       _LN_JUMP + _JUMPS_BY_PI),
    f"rubi:{_533}:3": ([], [_SQUARE, _TWO_LINEAR], _ARCTAN_LN_CUT, _LN_JUMP + _JUMPS_BY_PI),
    f"rubi:{_533}:4": ([], [_SQUARE_INVERSE, "Multiply[2, Power[Add[1, Multiply[-1, ImaginaryI, c, x]], -1]]", _TWO_LINEAR],
                       _ARCTAN_LN_CUT, _LN_JUMP + _JUMPS_BY_PI),
    **{rule: ([], ["Add[2, Multiply[-2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]]", square], _ARCTAN_LN_CUT,
              _LN_JUMP + _JUMPS_BY_PI)
       for rule, square in ((f"rubi:{_534}:3", _SQUARE), (f"rubi@{RELEASE}:{_534}.m:4", _SQUARE_INVERSE))},
    f"rubi:{_5_3}5.3.6 Exponentials of inverse tangent:71": (
        [], ["Multiply[ImaginaryI, c, Add[a, Multiply[b, x]]]", "Add[1, Power[Power[Multiply[c, Add[a, Multiply[b, x]]], -1], 2]]"],
        "the integrand contains an arctangent that jumps, or the result has a power of i c (a + b x) where this is a negative real "
        "number. The power has no value there, unless the exponent is an integer, although the integrand has one.", _NO_POWER),
    f"rubi:{_5_3}5.3.6 Exponentials of inverse tangent:74": (
        [], ["Add[1, Multiply[-1, ImaginaryI, Add[a, Multiply[b, x]]]]", "Add[-1, Multiply[ImaginaryI, Add[a, Multiply[b, x]]]]",
             "Add[1, Power[Power[Add[a, Multiply[b, x]], -1], 2]]"],
        "the integrand contains an arctangent that jumps, or the result has powers of 1 - i (a + b x) and -1 + i (a + b x) where one of "
        "them is a negative real number. The power has no value there, unless the exponent is an integer, although the integrand can "
        "have one.", _NO_POWER),
    **{f"{r}:{_5_3}5.3.6 Exponentials of inverse tangent{n}": ([], [cut], _CONJUGATE_BODY.format(w),
                                                              _NO_POWER) for r, n, cut, w in (
        ("rubi", ":29", "Add[1, Power[Multiply[a, x], 2]]", "1 + (a x)^2"),
        ("rubi", ":32", "Add[1, Power[Power[Multiply[a, x], -1], 2]]", "1 + 1/(a x)^2"))},
    **{f"{r}:{_5_3}5.3.6 Exponentials of inverse tangent{n}": ([], ["x", "Add[1, Power[Multiply[a, x], 2]]"],
        "the new integral has a power of x and powers of the factors 1 - i a x and 1 + i a x of 1 + (a x)^2. They have no "
        "value where x or the factor is a negative real number, unless the exponent is an integer, although the integrand "
        "can have one there.", _NO_POWER) for r, n in (("rubi", ":33"), (f"rubi@{RELEASE}", ".m:35"))},
    **{rule: ([], cuts, _LN_BODY, _INTEGRAND_JUMPS) for cuts, rules in _LN_BODIES for rule in rules},
    **{rule: ([], cuts, _LN_ARCTAN_BODY, _INTEGRAND_JUMPS) for cuts, rules in _LN_ARCTAN_BODIES for rule in rules},
    f"rubi:{_534}:137": (
        [], [_LN_SQUARE, "Multiply[Power[c, 2], Power[x, 2]]", _SQUARE_INVERSE],
        "ln(z) has a value where z is a negative real number, and arctan(z) where 1 + z^2 is one, but they are not continuous "
        "there. The integrand contains ln(f + g x^2) and arctan(1/(c x)), and the second new integral ln(c^2 x^2).",
        " On the first and the last cut the integrand itself jumps, and on the second one the second new integrand does "
        "(checked numerically at 12 random points of each cut, not proved in Lean). Over ℂ, a function that is not continuous "
        "at a point has no antiderivative near it (proved in Lean: no_antiderivative_of_not_continuousAt in "
        "OSR/Toolkit/JumpNoAntiderivative.lean), so the exclusion is necessary for general parameters."),
    **{f"{r}:2 Exponentials/2.2 (c+d x)^m (F^(g (e+f x)))^n (a+b (F^(g (e+f x)))^n)^p{m}:1":
       (*[["Add[1, Multiply[Multiply[b, Power[Power[F, Multiply[g, Add[e, Multiply[f, x]]]], n]], Power[a, -1]]]"]] * 2,
        "the result contains the logarithm of 1 + b (F^(g (e + f x)))^n/a, which has no value over R and is not continuous "
        "over C where that is a negative real number, although the integrand has a value there.")
       for r, m in (("rubi", ""), (f"rubi@{RELEASE}", ".m"))},
    **{f"rubi:2 Exponentials/2.3 Miscellaneous exponentials:{n}": ([], [_LN_LINEAR, "Add[d, Multiply[e, x]]"],
        "the integrand contains a logarithm and the result a power of d + e x, which are not continuous over C where the "
        "argument or the base is a negative real number.") for n in (74, 76)},
    **{r: ([], ["Add[d, Multiply[e, x]]"],
        "the result contains the power k m of d + e x, which has no value over C where d + e x is a negative real number, "
        "unless the exponent is an integer, although the integrand can have a value there.", _NO_POWER) for r in (
            "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:14",
            "rubi:2 Exponentials/2.3 Miscellaneous exponentials:107")},
    **{f"{r}:2 Exponentials/{sec}:{n}": ([], [cut], why.format(z)) for r, sec, n, cut, why, z in (
        ("rubi", "2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p", 3, _W_LINEAR, _W_EXPEI, "f g (c + d x) ln(F)/d"),
        ("rubi", "2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p", 6, _W_LINEAR_NEG, _W_GAMMA, "-f g (c + d x) ln(F)/d"),
        ("rubi", "2.3 Miscellaneous exponentials", 12, _W_POWER_NEG, _W_GAMMA, "-b (c + d x)^n ln(F)"),
        ("rubi", "2.3 Miscellaneous exponentials", 14, _W_POWER, _W_EXPEI, "b (c + d x)^n ln(F)"),
        ("rubi", "2.3 Miscellaneous exponentials", 21, _W_POWER_NEG, _W_GAMMA, "-b (c + d x)^n ln(F)"),
        ("rubi", "2.3 Miscellaneous exponentials", 41, _W_SQUARE, _W_EXPEI, "(b + 2 c x)^2 ln(F)/(4 c)"),
        (f"rubi@{RELEASE}", "2.3 Miscellaneous exponentials.m", 99, _W_NESTED_NEG, _W_GAMMA,
         "-d (c (a + b x)^n)^m ln(F)"))},
    **{f"rubi:2 Exponentials/2.3 Miscellaneous exponentials:{n}":
       ([], ["Add[1, Multiply[b, Power[a, -1], Power[F, Multiply[e, Add[c, Multiply[d, x]]]]]]"], why) for n, why in (
        (56, _W_2F1), (57, _W_2F1 + " The power of (a + b F^(e (c + d x)))/a in the result has its cut there, too."))},
    "rubi:2 Exponentials/2.3 Miscellaneous exponentials:52":
       ([], ["Add[1, Multiply[b, Power[a, -1], Power[F, Multiply[e, Add[c, Multiply[d, x]]]]]]"],
        "the result contains a power of 1 + b F^(e (c + d x))/a, which is not continuous over C where that is a negative "
        "real number, although the integrand is."),
    **{f"rubi:3 Logarithms/{r}": ([], [_CXN], _LN_CUT) for r in (
        "3.1.1 (a+b log(c x^n))^p:5", "3.1.1 (a+b log(c x^n))^p:6", "3.1.2 (d x)^m (a+b log(c x^n))^p:2",
        "3.1.2 (d x)^m (a+b log(c x^n))^p:10", "3.1.5 u (a+b log(c x^n))^p:27",
        "3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:11", "3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:12")},
    "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:3": ([], ["Add[d, Multiply[e, x]]"], _W_LN_PARTS_X),
    **{r: ([], [cut, _CXN], _W_LN_PARTS.format(z)) for cut, z, rules in (
        ("Add[1, Multiply[e, x, Power[d, -1]]]", "1 + e x/d", (
            "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:4",
            f"rubi@{RELEASE}:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m:7")),
        ("Add[1, Multiply[e, Power[x, r], Power[d, -1]]]", "1 + e x^r/d", (
            "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:4",
            "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:5",
            f"rubi@{RELEASE}:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m:6",
            f"rubi@{RELEASE}:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:7")),
        ("Add[1, Multiply[d, Power[Multiply[e, Power[x, r]], -1]]]", "1 + d/(e x^r)", (
            "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:8",
            "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:14")))
       for r in rules},
    **{f"rubi:3 Logarithms/{r}": ([], ["Add[1, Multiply[e1, e2, Power[Multiply[d1, d2], -1], Power[x, 2]]]"], _TWO_FACTORS) for r in (
        "3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:14", "3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:15")},
    **{r: ([], [y, arg], _W_LN_PARTS.format(z)) for y, z, arg, rules in (
        (_Y_ABX, "-(b c - a d)/(d (a + b x))", _LN_RATIO, (f"rubi:{_3_2_1}:7",)),
        (_Y_ABX, "-(b c - a d)/(d (a + b x))", _LN_TWO_POWERS, (f"rubi:{_3_2_1}:8",)),
        (_Y_CDX, "(b c - a d)/(b (c + d x))", _LN_RATIO, (f"rubi:{_3_2_1}:9",)),
        (_Y_CDX, "(b c - a d)/(b (c + d x))", _LN_TWO_POWERS, (f"rubi:{_3_2_1}:10",)),
        (_FGX, "f + g x", _LN_RATIO, (f"rubi:{_3_2_1}:11", f"rubi@{RELEASE}:{_3_2_1}.m:12")),
        (_FGX, "f + g x", _LN_TWO_POWERS, (f"rubi:{_3_2_1}:12", f"rubi@{RELEASE}:{_3_2_1}.m:13")),
        (_GHX, "g + h x", _LOG_ARGUMENT, (f"rubi:{_3_2_3}:3", f"rubi:{_3_2_3}:6", f"rubi@{RELEASE}:{_3_2_3}.m:3",
                                          f"rubi@{RELEASE}:{_3_2_3}.m:7"))) for r in rules},
    f"rubi:{_3_2_2}:2": ([], [_LN_TWO_POWERS], _LN_CUT),
    **{f"rubi:{_3_2_2}:{n}": ([], [f"Multiply[{_ABX}, Power[{_CDX}, -1]]"], _W_RATIO_POWER,
                              _C_RATIO_POWER) for n in (5, 6)},
    **{f"rubi:{_3_2_3}:{n}": ([], [f"Power[{_ABX}, Multiply[p, r]]", f"Power[{_CDX}, Multiply[q, r]]", _ABX, _CDX, _LOG_ARGUMENT],
                              _W_SPLIT_POWERS, _C_SPLIT_POWERS) for n in (5, 9)},
    f"rubi:{_3_2_3}:13": ([], [_ABX, _CDX, _LOG_ARGUMENT], _W_SPLIT_LOG),
    f"rubi:{_3_3}:4": ([], ["x"], _LN_X_CUT),
    **{r: ([], [_Y_FGX, _CDEX], _W_LN_PARTS.format("e (f + g x)/(e f - d g)")) for r in (
        f"rubi:{_3_3}:6", f"rubi:{_3_3}:8", f"rubi@{RELEASE}:{_3_3}.m:6", f"rubi@{RELEASE}:{_3_3}.m:8")},
    **{f"rubi:{_3_3}:{n}": ([], [_CDEX], _LN_CUT) for n in (9, 53)},
    f"rubi:{_3_3}:17": ([], ["Add[1, Multiply[g1, g2, Power[Multiply[f1, f2], -1], Power[x, 2]]]"], _W_ROOT_FACTOR),
    f"rubi:{_3_3}:38": ([], ["x", _CDEX], _LN_X_CUT),
    f"rubi:{_3_3}:40": ([], ["x", _CDEX, "Multiply[h, Power[Add[i, Multiply[j, x]], m]]"], _LN_X_CUT),
    f"rubi:{_3_3}:43": ([], ["Add[i, Multiply[j, x]]", "Multiply[h, Power[Add[i, Multiply[j, x]], m]]"],
                        _W_LN_PARTS.format("i + j x")),
    f"rubi:{_3_4}:13": ([], [_FGX, "Multiply[c, Power[Add[d, Multiply[e, Power[x, n]]], p]]"], _W_LN_PARTS.format("f + g x")),
    f"rubi:{_3_5}:2": ([], ["x", "Multiply[c, Power[Log[Multiply[d, Power[x, n]]], p]]", "Multiply[d, Power[x, n]]"], _LN_X_CUT),
    f"rubi:{_3_5}:8": ([], ["Add[1, Multiply[e, Power[d, -1], Power[Power[F, Multiply[c, Add[a, Multiply[b, x]]]], n]]]",
                            "Add[d, Multiply[e, Power[Power[F, Multiply[c, Add[a, Multiply[b, x]]]], n]]]"],
                       _W_LN_PARTS.format("1 + e (F^(c (a + b x)))^n/d")),
    **{r: ([], [_LN_ROOT.format(m)], _LN_CUT) for r, m in (
        (f"rubi:{_3_5}:9", "Multiply[b, x], "), (f"rubi:{_3_5}:10", ""), (f"rubi@{RELEASE}:{_3_5}.m:17", ""),
        (f"rubi:{_3_5}:11", "Multiply[b, x], "), (f"rubi:{_3_5}:12", ""), (f"rubi@{RELEASE}:{_3_5}.m:19", ""))},
    **{f"rubi:{_3_5}:{n}": ([], [f"Add[Multiply[a, Power[x, m]], Multiply[b, Power[Log[{_CXN}], q]]]", _CXN],
                            _W_LN_PARTS.format("a x^m + b ln(c x^n)^q")) for n in (14, 17, 18, 19)},
    f"rubi:{_3_5}:22": ([], [_CXN], _LN_CUT),
    f"rubi:{_3_5}:44": ([], ["Multiply[a, Power[x, n]]"], _LN_CUT, _INNER_JUMPS),
    "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:4":
        ([], ["Log[Multiply[c, x]]", "Multiply[c, x]"], _LN_CUT),
    "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:2":
        ([], ["Multiply[c, x]"], _LN_CUT),
    "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:32":
        ([], ["Multiply[d, Add[e, Multiply[f, Power[x, m]]]]", _CXN], _LN_CUT),
    **{f"rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:{n}": ([], [_CXN], _LN_CUT)
       for n in (36, 38, 39)},
    "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:17":
        ([], [f"Add[1, Multiply[g, {_ABX}, Power[{_CDX}, -1]]]", _LOG_ARGUMENT], _LN_CUT),
    "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:19":
        ([], [_LOG_ARGUMENT], _LN_CUT),
    "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:3":
        ([], ["Multiply[c, Add[d, Multiply[e, Power[x, n]]]]"], _LN_CUT),
    **{"rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/"
       f"7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:{n}": (
           [], ["Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]"],
           "Sqrt[1 - c^2 x^2], Hypergeometric2F1, and HypergeometricPFQ in the result have branch cuts where "
           "c^2 x^2 is a real number of at least 1, and the integrand has a value there.") for n in (34, 35)},
    **{f"{source}/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n{n}": (
           [], ["Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]"],
           "Sqrt[1 - c^2 x^2] in the result has a branch cut where c^2 x^2 is a real number of at least 1, and "
           "the integrand has a value there.")
       for source, numbers in ((f"rubi@{RELEASE}:7 Inverse hyperbolic functions", (".m:5", ".m:8", ".m:27")),
                               ("rubi:7 Inverse hyperbolic functions", (":23", ":24", ":29"))) for n in numbers},
    **{f"rubi@{RELEASE}:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/"
       f"7.3.6 Exponentials of inverse hyperbolic tangent.m:{n}": (
           [], ["x"],
           "the result and the new integral have powers of 1/x, which have no value where x is a negative real number, unless "
           "the exponent is an integer, although the integrand can have one there.", _NO_POWER) for n in (52, 53, 57, 59, 60)},
    **{f"rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/{n}": ([], ["x"], _LN_X) for n in (
        "7.3.4 Miscellaneous inverse hyperbolic tangent:15", "7.3.4 Miscellaneous inverse hyperbolic tangent:16",
        "7.3.7 Miscellaneous inverse hyperbolic tangent:15")},
    "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:19": (
        [], ["Atanh[Multiply[c, x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]]]"], _LN_CUT),
    "rubi:3 Logarithms/3.5 Miscellaneous logarithms:7":
        ([], [f"Add[1, Multiply[e, Power[Power[F, Multiply[c, {_ABX}]], n]]]"], _LN_CUT),
    "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/"
    "1.1.2.3 (a+b x^2)^p (c+d x^2)^q:25": (
        [], ["Multiply[Add[c, Multiply[d, Power[x, 2]]], Power[c, -1]]"],
        "EllipticF[ArcSin[w], 1/2] has a branch cut where 1 - w^2/2 = c/(c + d x^2) is a negative real "
        "number, and the integrand has a value there."),
    "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:19": (
        [], ["Add[1, Exp[Multiply[2, Add[d, Multiply[e, x]]]]]"],
        "Hypergeometric2F1 has a branch cut where 1 - z is a negative real number or 0, for its last "
        "argument z, and the integrand has a value where 1 - z < 0. For n <= 0 the function is a polynomial "
        "in z, and the exclusion is not necessary."),
    "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/"
    "1.1.2.3 (a+b x^2)^p (c+d x^2)^q:31": (
        [], [_QUADRATIC_RATIO],
        "Hypergeometric2F1 has a branch cut where 1 - z is a negative real number or 0, for its last "
        "argument z, and the integrand has a value there."),
    "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/"
    "1.1.3.3 (a+b x^n)^p (c+d x^n)^q:40": (
        [], [_QUADRATIC_RATIO, "Add[1, Multiply[d, Power[c, -1], Power[x, 2]]]"],
        "the last square root and the arctangent in the result have branch cuts there, and the "
        "integrand has a value."),
    "rubi@" + RELEASE + ":7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/"
    "7.3.6 Exponentials of inverse hyperbolic tangent.m:82": (
        [], [f"Add[1, Multiply[c, {_ABX}]]", f"Add[1, Multiply[-1, Multiply[c, {_ABX}]]]"],
        "the new integral has arctanh(c (a + b x)), which has no value on its branch cuts, although "
        "the integrand can have one.", _NO_VALUE),
    **{f"rubi:8 Special functions/{s}:{n}": ([], [_CXN], _LN_CUT) for s, ns in (
        ("8.1 Error functions", (49, 50, 51, 53, 54, 55)),
        ("8.2 Fresnel integral functions", (51, 52, 54, 55)),
        ("8.3 Exponential integral functions", (20,)),
        ("8.4 Trig integral functions", (25, 26, 28, 29)),
        ("8.5 Hyperbolic integral functions", (25, 26, 28, 29)),
        ("8.6 Gamma functions", (18,))) for n in ns},
    **{"rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/"
       f"7.3.1 u (a+b arctanh(c x^n))^p:{n}": (["x"], ["x"], _LN_X, _LN_X_ZERO) for n in (3, 4)},
    **{"rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/"
       f"7.3.1 u (a+b arctanh(c x^n))^p:{n}": ([], ["u"], _LN_CUT, _JUMPS_U) for n in range(137, 141)},
    **{f"rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:{n}": (
        [], ["Add[1, Power[Multiply[c, x], 2]]", _W2] if n % 2 else
        ["Add[1, Power[Power[Multiply[c, x], -1], 2]]", _W1, _W2], _ARCTAN_RESULT) for n in range(5, 9)},
    **{f"rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:{n}": (
        [], ["Add[1, Power[Power[Multiply[c, x], -1], 2]]"], _ARCTAN_CUT, _JUMPS_RATIO) for n in (18, 84)},
    "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:83": (
        [], ["Add[1, Power[Multiply[c, x], 2]]", "Add[1, Multiply[ImaginaryI, Power[Multiply[c, x], -1]]]"],
        _RATIO_SEGMENT, _JUMPS_SEGMENT + _ROOT_SEGMENT),
    "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:103": (
        ["Multiply[c, x]"], ["Add[1, Power[Multiply[c, x], -1]]"], _RATIO_SEGMENT,
        _JUMPS_SEGMENT + _REAL_SEGMENT),
    **{f"rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:{n}": (
        [], [f"Add[1, Power[{'Multiply[c, x]' if n % 2 else 'Power[Multiply[c, x], -1]'}, 2]]"]
        + (["u"] if n < 121 else []),
        *((_ARCTAN_LN_CUT, _JUMPS_ARCTAN_U) if n < 121 else (_ARCTAN_CUT, _JUMPS_ARCTAN)))
       for n in range(117, 125)},
    "rubi:8 Special functions/8.1 Error functions:11": (["x"], ["x"], _LN_X),
    **{f"rubi:8 Special functions/{s}:{n}": ([], ["x"], _LN_X_ONLY) for s, ns in (
        ("8.3 Exponential integral functions", (3, 5)), ("8.4 Trig integral functions", (4,)),
        ("8.5 Hyperbolic integral functions", (4,)), ("8.6 Gamma functions", (2, 5))) for n in ns},
    **{f"rubi:8 Special functions/8.8 Polylogarithm function:{n}":
       ([], ["Multiply[f, Power[Add[d, Multiply[e, x]], n]]"], _LN_CUT) for n in (15, 18, 23, 24)},
    **{f"rubi:9 Miscellaneous/9.2 Piecewise linear functions:{n}": ([], [_ABX], _LN_CUT) for n in (18, 19)},
    **{f"rubi:9 Miscellaneous/9.2 Piecewise linear functions:{n}": ([], [
        "Multiply[D[v, x], u, Power[Add[Multiply[D[v, x], u], Multiply[-1, D[u, x], v]], -1]]"],
        "Hypergeometric2F1[..., z] with 1 - z = b u/(b u - a v) in the result, for a = u' and b = v', is not continuous "
        "where this is a negative real number.", why) for n, why in (
            (8, " The integrand can be continuous there."),
            (17, " The power (b u/(b u - a v))^m in the result has no value there."))},
    **{f"rubi:{_7_3}7.3.1 u (a+b arctanh(c x^n))^p:{n}": (
        [_SHIFTED], [_SHIFTED], _SHIFTED_WHY, _SHIFTED_JUMP.format(p=p)) for n, p in ((13, 2), (15, 3))},
    **{f"rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.12 (d+e x)^m tanh(a+b x+c x^2)^n:{n}": (
        [], [f"{f}[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]"],
        f"the logarithm of {f}[a + b x + c x^2] in the result has a value where its argument is a negative real number, but "
        "it is not continuous there, and the integrand has a value there.", _ONE_LOG_JUMPS)
       for f, n in (("Cosh", 3), ("Sinh", 4))},
    "rubi:8 Special functions/8.3 Exponential integral functions:22": (
        [], [_CXN, "Multiply[e, x]"], _SHIFTED_POWER, _SHIFT_JUMPS),
    "rubi:8 Special functions/8.6 Gamma functions:20": (
        [], [_CXN, "Multiply[e, x]"], _SHIFTED_POWER, _SHIFT_JUMPS),
    f"rubi:{_3_3}:41": ([], _SEVEN_LOGS, "the logarithms in the result have values where their arguments are negative real "
                        "numbers, but they are not continuous there, and the integrand has a value there.", _SEVEN_LOGS_WHY),
    "rubi:8 Special functions/8.9 Product logarithm function:30": (
        ["ProductLog[Multiply[a, x]]"], ["ProductLog[Multiply[a, x]]"],
        "the result contains the logarithm of ProductLog[a x], which has no value over R where "
        "a x < 0 and is not continuous over C where ProductLog[a x] is a negative real number, "
        "although the integrand has a value there."),
    **{f"rubi:8 Special functions/8.9 Product logarithm function:{n}": ([], [e], why, _LN_JUMPS if n == 33 else _W_NO_VALUE) for n, e, why in (
        (14, "ProductLog[Add[a, Multiply[b, x]]]", _W_EI.format("W", "ProductLog[a + b x]")),
        (18, "Multiply[-1, ProductLog[Add[a, Multiply[b, x]]]]", _W_GAMMA.format("-ProductLog[a + b x]")),
        (23, "Multiply[-1, p, ProductLog[Multiply[a, Power[x, n]]]]", _W_EI.format("-p W", "ProductLog[a x^n]")),
        (32, "Multiply[-1, Add[m, 1], ProductLog[Multiply[a, x]]]", _W_GAMMA.format("-(m + 1) ProductLog[a x]")),
        (33, "ProductLog[Multiply[a, Power[x, n]]]", _W_LN),
        (37, "Multiply[-1, p, ProductLog[Multiply[a, Power[x, n]]]]", _W_EI.format("-p W", "ProductLog[a x^n]")),
        (42, "Multiply[-1, Add[m, 1], ProductLog[Multiply[a, x]]]", _W_GAMMA.format("-(m + 1) ProductLog[a x]")))},
    **{f"rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:{n}": (
        [], ["x"], "the result contains (e x)^m and (1/x)^m. Over C the second has no value where x is a negative real "
        "number and m is not an integer, although the integrand can have one there.", _W_NO_VALUE) for n in (47, 48)},
    "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:18": (
        [], ["Multiply[d, Power[x, n]]"], "the result contains CoshIntegral[d x^n], which over C is not continuous where "
        "d x^n is a negative real number, although the integrand has a value there.", _LN_JUMPS),
    **{f"rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:{n}": (
        [], [f"Add[-1, {t}]", "x"], "the integral that remains has the power p of the first listed expression, which has no value "
        "where that expression is a negative real number, unless p is an integer, and both integrands have powers of x or "
        "ln(x), whose cut is the second one.", _NO_POWER) for n, t in (
            *((n, "Multiply[Power[E, Multiply[2, a, d]], Power[x, Multiply[2, b, d]]]") for n in (27, 31)),
            *((n, "Multiply[-1, Power[E, Multiply[2, a, d]], Power[x, Multiply[2, b, d]]]") for n in (28, 32)))},
    **{f"rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:{n}": (
        [], ["Multiply[c, Power[x, n]]", "x"], "the result and the integrals that remain contain powers of c x^n and of x, "
        "which have no value where the base is a negative real number, unless the exponent is an integer, although the "
        "integrand can have a value there.", _NO_POWER) for n in (25, 26)},
    "rubi:8 Special functions/8.3 Exponential integral functions:11": (
        [], ["x", "Multiply[-1, b, x]"],
        "the result contains ln(x), which is not continuous over C on the negative real axis, and ExpIntegralE[1, -b x], "
        "which has no value where -b x is a negative real number, although the integrand has a value there.",
        " On the first cut the result jumps by a constant that is not 0 (ln(x) jumps by 2 pi i, and its factor "
        "ExpIntegralEi[b x] + ExpIntegralE[1, -b x] is pi i or -pi i), and on the second the integral that remains has no "
        "value, so both exclusions are necessary."),
    "rubi:8 Special functions/8.8 Polylogarithm function:12": (
        [], ["Add[d, Multiply[e, x]]"],
        "the result contains ln(d + e x), which is not continuous over C where d + e x is a negative real number, "
        "although the integrand has a value there.",
        " The logarithm jumps by 2 pi i there, and no other term of the result makes up for it, so the exclusion "
        "is necessary."),
}

# Rules that hold except at isolated points (`CRule.excluded`):
# legacy id -> (the expressions whose zeros the rule leaves out, why it leaves them out).
_ARGUMENT = "Add[c, Multiply[d, x]]"
_LOGARITHM = "Add[a, Multiply[b, Log[Multiply[c, Power[x, n]]]]]"


_BY_PARTS_LINEAR = (
    ["Add[a, Multiply[b, x]]"],
    "RUBI integrates PolyLog[2, c (a + b x)] by parts, which leaves ln(1 - a c - b c x)/(a + b x) in "
    "the residual integral; it has no value where a + b x = 0, although the integrand has one.")


def _by_parts(section: str, function: str, factor: str) -> dict:
    """The rules for `function` (SinIntegral, SinhIntegral) that integrate by parts."""
    why = (f"RUBI integrates {function}[u] by parts, which leaves {factor}[u]/u in the residual "
           "integral; it has no value where u = 0, although the integrand has one.")
    at = {5: "Add[a, Multiply[b, x]]", **dict.fromkeys((13, 15, 17, 19, 21, 23), _ARGUMENT),
          25: _LOGARITHM, 28: _LOGARITHM}
    return {f"rubi:8 Special functions/{section}:{n}": ([e], why) for n, e in at.items()}


def _tangents(section: str, argument: str, rules: tuple) -> dict:
    """The rules with y = tan[w]/d whose integrands have values where cos[w] = 0."""
    return {f"rubi:{section}:{n}": (
        [f"Cos[{argument}]"],
        "RUBI substitutes y = tan[w]/d, and tan[w] has no value where cos[w] = 0, although the "
        "integrand can have one.") for n in rules}


def _root_ratios(section: str, argument: str, rules: tuple) -> dict:
    """The rules with y = sin[w] and a factor Cos[w]/(Sqrt[1 + Sin[w]] Sqrt[1 - Sin[w]])."""
    return {f"rubi:{section}:{n}": (
        [f"Cos[{argument}]"],
        "RUBI's result has the factor cos[w]/(Sqrt[a + b sin[w]] Sqrt[a - b sin[w]]) with a^2 = b^2, or "
        "its inverse, which changes sign and has no value where cos[w] = 0, although the integrand can "
        "have one.") for n in rules}


def _half_angles(section: str, inverse: str, factors: dict, source: str = "rubi:{}:{}") -> dict:
    """The rules for powers of a + b `inverse`[c + d x^2]: factor of the result -> rules."""
    return {source.format(section, n): (
        ["x"],
        f"RUBI's result has the factor {factor}, which has no value at x = 0, although a power of "
        f"a + b {inverse}[c + d x^2] with c^2 = 1 can have one there.")
        for factor, rules in factors.items() for n in rules}


def _double_zeros(section: str, function: str, argument: str, rules: tuple) -> dict:
    """The rules with a^2 = b^2 whose result has the denominator Sqrt[a + b sin[w]] (or csc)."""
    return {f"rubi:{section}:{n}": (
        [f"Add[a, Multiply[b, {function}[{argument}]]]"],
        f"RUBI's result has the denominator Sqrt[a + b {function.lower()}[w]] with a^2 = b^2, so it has no "
        f"value where a + b {function.lower()}[w] = 0, although the integrand can have one.") for n in rules}


def _split_roots(section: str, function: str, rule: int) -> dict:
    """The rule for a product with the factor Sqrt[c + d sin[w]] (or csc), split into c and d terms."""
    return {f"rubi:{section}:{rule}": (
        [f"Add[c, Multiply[d, {function}[Add[e, Multiply[f, x]]]]]"],
        f"RUBI writes Sqrt[c + d {function.lower()}[w]] as (c + d {function.lower()}[w])/Sqrt[c + d "
        f"{function.lower()}[w]], so the new integrals have no value where c + d {function.lower()}[w] = 0, "
        "although the integrand is 0 there.")}


def _rewritten_sums(section: str, function: str, zero: str, rules: tuple) -> dict:
    """The rules u (A + B T[w]) -> u (B + A/T[w]) T[w], also with a square: T -> rules."""
    return {f"rubi:4 Trig functions/4.7 Miscellaneous/{section}:{n}": (
        [f"{zero}[Add[a, Multiply[b, x]]]"],
        f"RUBI writes the integrand with {function}[a + b x], which has no value where "
        f"{zero}[a + b x] = 0, although the integrand can have one.") for n in rules}


def _unknown_functions(rule: str, argument: str, functions: dict) -> dict:
    """The rules u[T[w]] T'[w] and u[T[w]] T'[w]/T[w] with y = T[w]: T, T' -> rules."""
    return {rule.format(n): (
        [f"{cofactor}[{argument}]"],
        f"RUBI substitutes y = {function}[w]/d. Over ℝ, u may be defined on the values of {function} "
        f"alone; where {cofactor}[w] = 0 the new integrand u[d y] may then have no value on one side "
        "of the value of y, although the integrand has one. Over ℂ the rule also holds at these "
        "points, but the exclusion applies to the whole rule.")
        for (function, cofactor), rules in functions.items() for n in rules}


def _new_denominators(rules: dict) -> dict:
    """The rules that rewrite the integrand with a denominator that has further zeros:
    (section, denominator, the terms left out) -> rules."""
    return {f"{section}:{n}": (
        [term],
        f"RUBI's new integrals have a denominator that contains the factor {factor}; where it is 0 "
        "they have no value, although the integrand has one.")
        for (section, factor, term), ns in rules.items() for n in ns}


_ALGEBRAIC = "rubi:1 Algebraic functions/"
_TRINOMIAL = _ALGEBRAIC + "1.2 Trinomial products/"
_MISCELLANEOUS = _ALGEBRAIC + "1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions"
_D_MINUS_E_X = ("d - e x", "Add[d, Multiply[-1, e, x]]")
_A_MINUS_B_X = ("a - b x", "Add[a, Multiply[-1, b, x]]")


_INVERSE_VARIABLE = "The new integral has a power of 1/x, so the result has no value at x = 0, although the integrand can have one."
_NEW_DENOMINATOR = "The new integral divides by this term, so the result has no value at its zeros, although the integrand can have one."
_ROOT_TRINOMIAL = "RUBI's new integral has the denominator Sqrt[a + b x + c x^2]; at a double root of a + b x + c x^2 it has no value, although the integrand is 0 there."
_ROOT_BINOMIAL = "RUBI's new integral has the denominator Sqrt[a + c x^2]; if a = 0, it has no value at x = 0, although the integrand is 0 there."
EXCLUDED_POINTS = {
    "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:96": (["Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"], _ROOT_TRINOMIAL),
    "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:97": (["Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"], _ROOT_TRINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:156": (["Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"], _ROOT_TRINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:160": (["Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"], _ROOT_TRINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:72": (["Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"], _ROOT_TRINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:74": (["Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"], _ROOT_TRINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:75": (["Add[a, Multiply[c, Power[x, 2]]]"], _ROOT_BINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:71": (["Add[a, Multiply[c, Power[x, 2]]]"], _ROOT_BINOMIAL),
    "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m:92": (["Add[a, Multiply[c, Power[x, 2]]]"], _ROOT_BINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:76": (["Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"], _ROOT_TRINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:70": (["Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"], _ROOT_TRINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:68": (["Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"], _ROOT_TRINOMIAL),
    "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:161": (["Add[a, Multiply[c, Power[x, 2]]]"], _ROOT_BINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:73": (["Add[a, Multiply[c, Power[x, 2]]]"], _ROOT_BINOMIAL),
    "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m:91": (["Add[a, Multiply[c, Power[x, 2]]]"], _ROOT_BINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:77": (["Add[a, Multiply[c, Power[x, 2]]]"], _ROOT_BINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:69": (["Add[a, Multiply[c, Power[x, 2]]]"], _ROOT_BINOMIAL),
    "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:157": (["Add[a, Multiply[c, Power[x, 2]]]"], _ROOT_BINOMIAL),
    "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m:90": (["Add[a, Multiply[c, Power[x, 2]]]"], _ROOT_BINOMIAL),
    "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:95": (["Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"], _ROOT_TRINOMIAL),
    "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:47": (["Add[Power[c, 2], Multiply[Multiply[-1, Power[d, 2]], Power[x, Multiply[2, n]]]]"], _NEW_DENOMINATOR),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:85": (["Add[Power[d, 2], Multiply[Multiply[-1, Power[e, 2]], Power[x, Multiply[2, n]]]]"], _NEW_DENOMINATOR),
    "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:95": (["Add[Power[d, 2], Multiply[Multiply[-1, Power[e, 2]], Power[x, Multiply[2, n]]]]"], _NEW_DENOMINATOR),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:75": (["Add[Power[d, 2], Multiply[Multiply[-1, Power[e, 2]], Power[x, 4]]]"], _NEW_DENOMINATOR),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:107": (["Add[Power[d, 2], Multiply[Multiply[-1, Power[e, 2]], Power[x, 2]]]"], _NEW_DENOMINATOR),
    **{rule: (["x"], _INVERSE_VARIABLE) for rule in (
        "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:21",
        "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:47",
        "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:48",
        "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:51",
        "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:52",
        "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:35",
    )},
    "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:52": (
        ["x"], "RUBI's substitution divides by x, so the result has no value at x = 0, although the integrand can have one."),
    "rubi:8 Special functions/8.6 Gamma functions:20": (
        [_LOG_OF_POWER],
        "for p = 1, 2, ... the new integral has u^(p - 1), a power with a variable exponent, which has no value where "
        "u = d (a + b ln(c x^n)) is 0, although the integrand has one. These are isolated points; for any other p the "
        "integrand has no value there either."),
    **_new_denominators({
        (_TRINOMIAL + "1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p", *_D_MINUS_E_X):
            (119, 120, 126),
        (_TRINOMIAL + "1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p", *_D_MINUS_E_X):
            (1, 2, 5, 6, 12, 13, 20, 21),
        (_TRINOMIAL + "1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p",
         "d - e x^n", "Add[d, Multiply[-1, e, Power[x, n]]]"): (34,),
        ("rubi@" + RELEASE + ":1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/"
         "1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m",
         "Sqrt[a + b x + c x^2]", "Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"): (97,),
        (_ALGEBRAIC + "1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p",
         *_A_MINUS_B_X): (8, 9),
        (_MISCELLANEOUS, "x", "x"): (1,),
        (_MISCELLANEOUS, "a e^2 - c f^2 + (b e^2 - d f^2) x",
         "Add[Multiply[a, Power[e, 2]], Multiply[-1, c, Power[f, 2]], Multiply[Add[Multiply[b, "
         "Power[e, 2]], Multiply[-1, d, Power[f, 2]]], x]]"): (3,),
        (_MISCELLANEOUS, "a c^2 + (b c^2 - d^2) x^(2 n)",
         "Add[Multiply[a, Power[c, 2]], Multiply[Add[Multiply[b, Power[c, 2]], Multiply[-1, "
         "Power[d, 2]]], Power[x, Multiply[2, n]]]]"): (5,),
        (_MISCELLANEOUS, *_A_MINUS_B_X): (6,),
        (_MISCELLANEOUS, "c - d x", "Add[c, Multiply[-1, d, x]]"): (44, 45),
        (_MISCELLANEOUS, "c - d x^n", "Add[c, Multiply[-1, d, Power[x, n]]]"): (46,),
        ("rubi@" + RELEASE + ":1 Algebraic functions/1.4 Miscellaneous/"
         "1.4.3 Miscellaneous algebraic functions.m", "c^2 - a e^2 + c d x^n",
         "Add[Power[c, 2], Multiply[-1, a, Power[e, 2]], Multiply[c, d, Power[x, n]]]"): (63,),
        (_ALGEBRAIC + "1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions",
         "c - d x^n", "Add[c, Multiply[-1, d, Power[x, n]]]"): (104,)}),
    **_unknown_functions(
        "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:{}",
        "Multiply[c, Add[a, Multiply[b, x]]]",
        {("Sin", "Cos"): (15, 19, 35, 39), ("Cos", "Sin"): (16, 20, 36, 40),
         ("Cosh", "Sinh"): (18, 22, 38, 42)}),
    **_unknown_functions(
        "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:{}",
        "Add[e, Multiply[f, x]]", {("Sin", "Cos"): (57,), ("Cos", "Sin"): (58,)}),
    **_unknown_functions(
        "rubi@" + RELEASE + ":4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:{}",
        "Add[e, Multiply[f, x]]", {("Sin", "Cos"): (59,), ("Cos", "Sin"): (60,)}),
    **_tangents(
        "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p",
        "Add[e, Multiply[f, x]]", (35, 36, 39, 58, 59, 60, 63, 64, 65)),
    **_tangents(
        "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n", "Add[c, Multiply[d, x]]",
        (17,)),
    "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:18": (
        ["Sin[Add[c, Multiply[d, x]]]"],
        "RUBI substitutes y = cot[w], and cot[w] has no value where sin[w] = 0, although the "
        "integrand can have one."),
    **_half_angles(
        "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/"
        "7.2.6 Miscellaneous inverse hyperbolic cosine", "ArcCosh",
        {"1/x": (5, 7, 10, 12, 14, 16), "x/Sqrt[d x^2]": (8,)}),
    **_half_angles(
        "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine", "ArcSin",
        {"x/(Cos[ArcSin[c + d x^2]/2] - c Sin[ArcSin[c + d x^2]/2])": (9, 14, 17, 20, 23),
         "1/x": (12, 26)}),
    **_half_angles(
        "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine", "ArcCos",
        {"1/x": (10, 11, 13, 18, 19, 21, 22, 24, 25, 27), "x/Sqrt[-d x^2]": (15,),
         "x/Sqrt[d x^2]": (16,)}),
    **{f"rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:{n}": (
        ["Cos[Add[e, Multiply[f, x]]]"],
        "RUBI's result has the factor Sqrt[Cos[e + f x]^2]/Cos[e + f x], which changes sign and has no "
        "value where Cos[e + f x] = 0, although the integrand can have one.") for n in (37, 40)},
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:18": (
        ["Add[b, Multiply[2, c, x]]"],
        "RUBI's result has the denominator b + 2*c*x, so it has no value where b + 2*c*x = 0, "
        "although the integrand has one there if a - b^2/(4*c) > 0."),
    **{f"rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m:{n}": (
        ["Add[b, Multiply[2, c, x]]"],
        "RUBI's result has the factor Sqrt[(b + 2*c*x)^2]/(b + 2*c*x), which changes sign and has no "
        "value where b + 2*c*x = 0, although the integrand can have one there.") for n in (22, 23)},
    "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:32": (
        ["x"],
        "RUBI's result has the factor Sqrt[-b x^2]/(b x), which changes sign and has no value at x = 0, "
        "although ArcSin[Sqrt[1 + b x^2]]^n/Sqrt[1 + b x^2] has one there."),
    **_half_angles(
        "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine", "ArcSin",
        {"1/x": (12,)}, "rubi@" + RELEASE + ":{}.m:{}"),
    **_half_angles(
        "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine", "ArcCos",
        {"1/x": (13,)}, "rubi@" + RELEASE + ":{}.m:{}"),
    **{"rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/"
       f"1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:{n}": (
        ["x"],
        "RUBI's result has the factor x^(2 q - 3), and a power with a symbolic exponent has no value "
        "here at base 0, although the integrand has one.") for n in (30, 31)},
    **_by_parts("8.4 Trig integral functions", "SinIntegral", "Sin"),
    **_by_parts("8.5 Hyperbolic integral functions", "SinhIntegral", "Sinh"),
    "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:10": (
        ["Cos[Add[c, Multiply[d, x]]]"],
        "RUBI's result has the factor cos(c + d x)/Sqrt[cos(c + d x)^2], which changes sign and has no "
        "value where cos(c + d x) = 0, although (b sin(c + d x))^n can have one."),
    **_root_ratios("4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n", "Add[c, Multiply[d, x]]", (28,)),
    **_root_ratios("4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n",
                   "Add[e, Multiply[f, x]]", (22, 43, 51, 52, 55)),
    **_root_ratios("4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n",
                   "Add[e, Multiply[f, x]]", (24,)),
    **_double_zeros("4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n", "Sin",
                    "Add[c, Multiply[d, x]]", (13,)),
    **_double_zeros("4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n", "Sin",
                    "Add[e, Multiply[f, x]]", (4, 5, 37, 38, 39)),
    **_double_zeros("4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin)", "Sin",
                    "Add[e, Multiply[f, x]]", (15,)),
    **_double_zeros("4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m", "Csc",
                    "Add[e, Multiply[f, x]]", (6, 17, 18, 19)),
    **_double_zeros("4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n", "Csc",
                    "Add[e, Multiply[f, x]]", (4, 5)),
    **_double_zeros("4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec)", "Csc",
                    "Add[e, Multiply[f, x]]", (20,)),
    **_split_roots("4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n", "Sin", 22),
    **_split_roots("4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n", "Csc", 30),
    **_rewritten_sums("4.7.2 Tangent normalization rules", "Tan", "Cos", (7, 13, 15)),
    **_rewritten_sums("4.7.2 Tangent normalization rules", "Cot", "Sin", (8, 14, 16)),
    **_rewritten_sums("4.7.3 Secant normalization rules", "Sec", "Cos", (13, 19, 21)),
    **_rewritten_sums("4.7.3 Secant normalization rules", "Csc", "Sin", (14, 20, 22)),
    "rubi:8 Special functions/8.10 Bessel functions:3": (
        ["Add[a, Multiply[b, x]]"],
        "RUBI's result has the factor (a + b x)^(n + 1), and a power with a symbolic exponent has no "
        "value here at base 0; BesselJ[n, a + b x] has one there for n = 0, 1, …."),
    "rubi:8 Special functions/8.6 Gamma functions:8": (
        ["Add[a, Multiply[b, x]]"],
        "RUBI's residual integrals have (a + b x)^(n - 1), which has no value here where a + b x = 0, "
        "although Gamma[n, a + b x] has one there."),
    "rubi:8 Special functions/8.6 Gamma functions:23": (
        ["Add[a, Multiply[b, x]]"],
        "RUBI integrates Gamma[n, a + b x] by parts, which leaves (a + b x)^(n - 1) in the residual "
        "integral; it has no value here where a + b x = 0, although Gamma[n, a + b x] has one there "
        "for n = 1, 2, …."),
    **{f"rubi:8 Special functions/8.8 Polylogarithm function:{n}": _BY_PARTS_LINEAR
       for n in (11, 12, 13, 15, 18, 23, 24)},
    "rubi:8 Special functions/8.6 Gamma functions:18": (
        [_LOGARITHM],
        "RUBI integrates Gamma[p, u] by parts, which leaves u^(p - 1) in the residual integral; it "
        "has no value where u = 0, although Gamma[p, u] has one for p > 0."),
}
# Rubi helpers on one value, read as point heads.
POINT_HEADS = {"Denominator": "rubi1#Denominator", "Numerator": "rubi1#Numerator",
               "Gamma": "hypergeo0#gamma", "Erf": "rubi1#Erf", "Erfc": "rubi1#Erfc",
               "Erfi": "rubi1#Erfi", "FresnelS": "rubi1#FresnelS", "FresnelC": "rubi1#FresnelC",
               "ProductLog": "rubi1#ProductLog", "PolyLog": "rubi1#PolyLog",
               "EllipticF": "rubi1#EllipticF", "EllipticE": "rubi1#EllipticE",
               "EllipticPi": "rubi1#EllipticPi",
               "SinIntegral": "rubi1#SinIntegral", "CosIntegral": "rubi1#CosIntegral",
               "SinhIntegral": "rubi1#SinhIntegral", "CoshIntegral": "rubi1#CoshIntegral",
               "ExpIntegralEi": "rubi1#ExpIntegralEi", "LogIntegral": "rubi1#LogIntegral",
               "ExpIntegralE": "rubi1#ExpIntegralE",
               "LogGamma": "rubi1#LogGamma", "PolyGamma": "rubi1#PolyGamma",
               "Binomial": "combinat1#binomial", "Atan2": "rubi1#Atan2", "Zeta": "rubi1#Zeta", "BesselJ": "rubi1#BesselJ"}
# Point heads with more than one argument, and how many they take.
POINT_ARITY = {"PolyLog": 2, "EllipticF": 2, "EllipticE": 2, "EllipticPi": 3, "ExpIntegralE": 2,
               "PolyGamma": 2, "Binomial": 2, "Atan2": 2, "Zeta": 2, "BesselJ": 2}
# Guards: tests that only steer Rubi between rules by the form of terms and imply nothing about
# values (docs/core-v2.md, section 1); read as satisfied, whatever their polarity, and recorded
# in a `syntactic:` finding.
GUARDS = {"MatchQ", "SumQ", "NonsumQ", "InverseFunctionFreeQ", "FalseQ", "KnownSineIntegrandQ",
          "KnownSecantIntegrandQ", "KnownTangentIntegrandQ", "KnownCotangentIntegrandQ",
          "InertTrigFreeQ", "ComplexFreeQ", "CalculusFreeQ", "IntegralFreeQ", "AlgebraicFunctionQ"}
# Rubi's integrability tests (IntBinomialQ[a, b, c, n, m, p, x]: "(c x)^m (a + b x^n)^p is
# integrable in terms of non-hypergeometric functions"): they keep RUBI's recursion from ending in
# special functions and imply nothing about whether the rule's identity holds; read as satisfied
# and recorded in an `integrability:` finding. RUBI's pinned release does not define them (they
# come from its later maintenance revision), so they are not inlined.
INTEGRABILITY = {"IntBinomialQ", "IntQuadraticQ", "IntLinearQ"}
# Rubi's expansion helpers: each computes a term with the value of its arguments (u, or u v);
# read as that value and recorded in an `expansion:` finding (docs/core-v2.md, section 5).
EXPANSIONS = {"ExpandTrig", "ExpandTrigReduce", "ExpandTrigToExp", "TrigExpand", "ActivateTrig",
              "DeactivateTrig", "Factor", "Apart", "NormalizePowerOfLinear", "ExpandLinearProduct"}
# Rules with no instance over ℝ and the argument (the exporter makes the domain unsupported).
REAL_EMPTY = {row[0]: row[2] for row in (
    line.split("\t") for line in
    (ROOT / "data" / "no-instance.tsv").read_text(encoding="utf-8").splitlines()
    if line and not line.startswith("#")) if row[1] == "real"}
MARKER = "\u0001"
NO_SAMPLE = "sufficient, no sample outside"
RANGES_PATH = ROOT / "data" / "condition-ranges.tsv"


def load_ranges(path: pathlib.Path = RANGES_PATH) -> dict[str, list[tuple[str, ...]]]:
    """data/condition-ranges.tsv: rule id -> its rows (test, stated, real, complex, reason)."""
    out = collections.defaultdict(list)
    for line in path.read_text(encoding="utf-8").splitlines():
        if line and not line.startswith("#"):
            i, *cells = line.split("\t")
            if len(cells) != 5:
                raise ValueError(f"{path.name}: {i} has {len(cells) + 1} columns, not 6")
            out[i].append(tuple(cells))
    return dict(out)


RANGES = load_ranges()


def omsym(s: str) -> str:
    cd, name = s.split("#")
    return f"⟨{lean_str(cd)}, {lean_str(name)}⟩"


NUMERIC_PREDICATES = {"IntegerQ", "IntegersQ", "IGtQ", "ILtQ", "IGeQ", "ILeQ", "GtQ", "LtQ", "GeQ",
                      "LeQ", "RationalQ", "FractionQ", "HalfIntegerQ", "Greater", "Less",
                      "GreaterEqual", "LessEqual"}


def vname(atom: str) -> str:
    return atom.split("_")[0].rstrip(".")


def is_pattern_atom(atom) -> bool:
    return isinstance(atom, str) and bool(re.fullmatch(r"[A-Za-z][A-Za-z0-9]*[_.]+[A-Za-z]*", atom))


def subst_term(t, env: dict):
    """Replace the plain symbols of `t` named in env (With constants, Subst)."""
    if isinstance(t, list):
        return [t[0]] + [subst_term(a, env) for a in t[1:]]
    if isinstance(t, str) and vname(t) in env and not is_pattern_atom(t):
        return env[vname(t)]
    return t


class Ctx:
    """State of one translation: holes, helper and root notes."""

    def __init__(self, x: str):
        self.x = x
        self.holes: list[tuple[str, tuple]] = []  # (name, integrand)
        self.substs: list[tuple[str, tuple]] = []  # (name, point)
        self.helpers: set[str] = set()
        self.roots: set[str] = set()
        self.with_used = False
        # Second batch: variables v with LinearQ[v, x] or QuadraticQ[v, x], read as the
        # polynomial v0 + v1 x (+ v2 x^2): v -> [v0, v1(, v2)].
        self.linear: dict[str, list[str]] = {}
        self.features: set[str] = set()
        self.freeq: set[str] = set()
        # core v2
        self.v2 = False
        self.shapes = False  # rewritten by scripts/rubi_shapes.py
        self.agree = False  # rewritten by scripts/rubi_readings.py: see `literal`
        self.funcs: set[str] = set()  # wildcards read as function metavariables
        self.expansions: set[str] = set()
        self.markers: dict[str, str] = {}  # local bound to a residual integral -> its hole
        self.used: set[str] = set()  # every name of the rule, for fresh ones
        self.integer_parts: dict[str, tuple] = {}  # argument of IntPart/FracPart -> its integer k

    def sub(self) -> "Ctx":
        """A context for a residual integrand: its own holes, the same reading of variables."""
        inner = Ctx(self.x)
        inner.linear = self.linear
        inner.features = self.features
        inner.freeq = self.freeq
        inner.v2 = self.v2
        inner.shapes = self.shapes
        inner.agree = self.agree
        inner.funcs = self.funcs
        inner.expansions = self.expansions
        inner.markers = self.markers
        inner.used = self.used
        inner.integer_parts = self.integer_parts
        return inner

    def integer_part(self, arg: tuple) -> tuple:
        """The integer standing for IntPart of `arg`: a function metavariable `k` applied to it."""
        key = repr(arg)
        if key not in self.integer_parts:
            name = next(n for n in ["k"] + [f"k{i}" for i in range(1, 99)] if n not in self.used)
            self.used.add(name)
            self.integer_parts[key] = (name, arg)
        return ("fn", self.integer_parts[key][0], [arg])

    def hole(self, integrand: tuple, point=None) -> tuple:
        name = f"I{len(self.holes) + 1}"
        self.holes.append((name, integrand))
        if point is not None:
            self.substs.append((name, point))
        return ("var", name)


def chain(op: str, args: list) -> tuple:
    acc = args[0]
    for a in args[1:]:
        acc = ("app2", op, acc, a)
    return acc


def subst_expr(e: tuple, var: str, g: tuple) -> tuple:
    if e[0] == "var":
        return g if e[1] == var else e
    if e[0] in ("int", "pi"):
        return e
    if e[0] == "app1":
        return ("app1", e[1], subst_expr(e[2], var, g))
    if e[0] == "app2":
        return ("app2", e[1], subst_expr(e[2], var, g), subst_expr(e[3], var, g))
    if e[0] == "pow":
        return ("pow", subst_expr(e[1], var, g), subst_expr(e[2], var, g))
    if e[0] in ("head", "fn"):
        return (e[0], e[1], [subst_expr(a, var, g) for a in e[2]])
    if e[0] == "bind":
        _, sym, y, bodies, args = e
        if y != var:
            if y in expr_vars(g):
                raise Unsupported("Subst", "a substitution into a binder head that would capture")
            bodies = [subst_expr(b, var, g) for b in bodies]
        return ("bind", sym, y, bodies, [subst_expr(a, var, g) for a in args])
    raise AssertionError(e)


def is_x(t, ctx: Ctx) -> bool:
    return isinstance(t, str) and vname(t) == ctx.x


def _add(a: tuple, b: tuple) -> tuple:
    if a == ("int", 0):
        return b
    if b == ("int", 0):
        return a
    return ("app2", "add", a, b)


def _mul(a: tuple, b: tuple) -> tuple:
    if a == ("int", 0) or b == ("int", 0):
        return ("int", 0)
    if a == ("int", 1):
        return b
    if b == ("int", 1):
        return a
    return ("app2", "mul", a, b)


def derivative(e: tuple, x: str) -> tuple:
    """Mathematica's D[e, x] of a polynomial expression in x (sums, products, integer powers).

    Only for polynomials, whose derivative is again a polynomial defined wherever e is; other
    terms are unsupported. Terms free of x have derivative 0."""
    if x not in expr_vars(e):
        return ("int", 0)
    k = e[0]
    if k == "var":
        return ("int", 1)
    if k == "app2" and e[1] == "add":
        return _add(derivative(e[2], x), derivative(e[3], x))
    if k == "app2" and e[1] == "mul":
        return _add(_mul(derivative(e[2], x), e[3]), _mul(e[2], derivative(e[3], x)))
    if k == "pow" and e[2][0] == "int" and e[2][1] >= 1:
        n = e[2][1]
        low = e[1] if n == 2 else ("pow", e[1], ("int", n - 1))
        return _mul(_mul(("int", n), low), derivative(e[1], x))
    raise Unsupported("D", "D of a term that is not a polynomial in x")


def conv(t, ctx: Ctx, in_result: bool, point=None) -> tuple:
    """A FullForm term as an expression tuple; holes only in results."""
    if isinstance(t, bool):
        raise Unsupported(str(t))
    if isinstance(t, int):
        return ("int", t)
    if isinstance(t, float):
        raise Unsupported("a floating-point number")
    if isinstance(t, str):
        if t == "Pi":
            return ("pi",)
        if t == "E":
            return ("app1", "exp", ("int", 1))
        if ctx.v2 and t.startswith(MARKER):
            return ("var", ctx.markers[t])
        if ctx.v2 and t in ("ImaginaryI", "I"):
            return ("head", "nums1#i", [])
        if ctx.v2 and t == "EulerGamma":
            return ("head", "nums1#gamma", [])
        if t in ("ImaginaryI", "I"):
            raise Unsupported("ImaginaryI", "the imaginary unit, which v1 does not interpret")
        if t in SPECIAL_FUNCTIONS or t.startswith("$"):
            raise Unsupported(t)
        if vname(t) in ctx.linear:
            cs = ctx.linear[vname(t)]
            acc = ("app2", "add", ("var", cs[0]), ("app2", "mul", ("var", cs[1]), ("var", ctx.x)))
            if len(cs) > 2:
                acc = ("app2", "add", acc,
                       ("app2", "mul", ("var", cs[2]), ("pow", ("var", ctx.x), ("int", 2))))
            return acc
        if ctx.v2 and vname(t) in ctx.funcs:
            return ("fn", vname(t), [("var", ctx.x)])
        return ("var", vname(t))
    head, args = t[0], t[1:]
    if not isinstance(head, str):
        raise Unsupported("a compound head")
    if ctx.v2:
        e = conv_v2(head, args, t, ctx, in_result, point)
        if e is not None:
            return e
    if (head == "Coefficient" and len(args) == 3 and isinstance(args[0], str)
            and vname(args[0]) in ctx.linear and is_x(args[1], ctx) and isinstance(args[2], int)
            and args[2] >= 0):
        cs = ctx.linear[vname(args[0])]
        return ("var", cs[args[2]]) if args[2] < len(cs) else ("int", 0)
    if head == "D" and len(args) == 2 and is_x(args[1], ctx) and ctx.v2:
        # the polynomial derivative of v1 first, for a term with no core v2 construct (it would
        # read a function metavariable as a constant)
        v2_atoms = ctx.funcs | set(POINT_HEADS) | X_BINDERS | EXPANSIONS | {
            "Complex", "ImaginaryI", "I", "IntHide", "Coefficient", "Coeff"}
        names = {a for a in atoms(args[0], set())} | set(heads_of(args[0]))
        try:
            if names & v2_atoms or any(a.startswith(MARKER) for a in names):
                raise Unsupported("D")
            return conv(["D"] + list(args), _v1_view(ctx), in_result, point)
        except Unsupported:
            ctx.features.add("D")
            return ("bind", "calculus1#diff", ctx.x, [conv(args[0], ctx, in_result, point)],
                    [("var", ctx.x)])
    if head == "D" and len(args) == 2 and is_x(args[1], ctx):
        # Only of terms in x, the FreeQ metavariables and the variables read as polynomials: a
        # wildcard without FreeQ is stated only where it is free of x, where D would be 0.
        if not atoms(args[0], set()) <= ctx.freeq | set(ctx.linear) | {ctx.x, "Pi", "E"}:
            raise Unsupported("D", "D of a wildcard that may depend on x")
        ctx.features.add("D")
        return derivative(conv(args[0], ctx, in_result, point), ctx.x)
    if head in ("Add", "Multiply", "Star"):
        if not args:
            raise Unsupported(f"empty {head}")
        xs = [conv(a, ctx, in_result, point) for a in args]
        return chain("add" if head == "Add" else "mul", xs)
    if head == "Power" and len(args) == 2:
        if args[0] == "E":
            return ("app1", "exp", conv(args[1], ctx, in_result, point))
        return ("pow", conv(args[0], ctx, in_result, point), conv(args[1], ctx, in_result, point))
    if head == "Sqrt" and len(args) == 1:
        return ("app2", "root", conv(args[0], ctx, in_result, point), ("int", 2))
    if head == "Rt" and len(args) == 2:
        if not isinstance(args[1], int) or args[1] < 2:
            raise Unsupported("Rt", "Rt with a symbolic or non-positive index")
        ctx.roots.add("Rt")
        u = conv(args[0], ctx, in_result, point)
        if args[1] == 2:
            return ("app2", "root", u, ("int", 2))
        return ("pow", u, ("pow", ("int", args[1]), ("int", -1)))
    if head in OP1 and len(args) == 1:
        return ("app1", OP1[head], conv(args[0], ctx, in_result, point))
    if head in RECIPROCAL_INVERSE and len(args) == 1:
        return ("app1", RECIPROCAL_INVERSE[head], ("pow", conv(args[0], ctx, in_result, point), ("int", -1)))
    if head in IDENTITY_HELPERS:
        if head in ("ExpandIntegrand",) and len(args) == 3:
            ctx.helpers.add(head)
            return ("app2", "mul", conv(args[0], ctx, in_result, point), conv(args[1], ctx, in_result, point))
        if len(args) == 1 or (len(args) == 2 and isinstance(args[1], str) and vname(args[1]) == ctx.x):
            ctx.helpers.add(head)
            return conv(args[0], ctx, in_result, point)
        raise Unsupported(head, f"{head} with {len(args)} arguments")
    if head == "Dist" and len(args) in (2, 3):
        ctx.helpers.add(head)
        return ("app2", "mul", conv(args[0], ctx, in_result, point), conv(args[1], ctx, in_result, point))
    if head in ("Int", "Unintegrable", "CannotIntegrate") + (("IntHide",) if ctx.v2 else ()) and len(args) == 2:
        if not in_result:
            raise Unsupported("Int", "an integral outside the result")
        if not (isinstance(args[1], str) and vname(args[1]) == ctx.x):
            raise Unsupported("Int", "an integral in another variable")
        if head not in ("Int", "IntHide"):
            ctx.helpers.add(head)
        inner = ctx.sub()
        h = conv(args[0], inner, False)
        ctx.helpers |= inner.helpers
        ctx.roots |= inner.roots
        return ctx.hole(h, point)
    if head == "Subst" and len(args) == 3:
        if not (isinstance(args[1], str) and vname(args[1]) == ctx.x):
            raise Unsupported("Subst", "a substitution for another variable")
        if not in_result:
            raise Unsupported("Subst", "a substitution outside the result")
        g = conv(args[2], ctx, False)
        if point is not None:
            g = subst_expr(g, ctx.x, point)
        if isinstance(args[0], list) and args[0] and args[0][0] in ("Int", "Unintegrable"):
            return conv(args[0], ctx, True, g)
        # Subst[u, x, g] = u with x replaced by g.
        inner = conv(args[0], ctx, True, g)
        return subst_expr(inner, ctx.x, g)
    if head == "With" and len(args) == 2:
        raise Unsupported("With", "With below the top of the result")
    if head in SPECIAL_FUNCTIONS:
        raise Unsupported(head)
    raise Unsupported(head)


def heads_of(t) -> list:
    if isinstance(t, list) and t:
        return ([t[0]] if isinstance(t[0], str) else []) + [h for z in t[1:] for h in heads_of(z)]
    return []


def _v1_view(ctx: Ctx) -> Ctx:
    """The context read as v1 would, for one D: the polynomial derivative is tried first, and
    only a term it cannot differentiate becomes the binder head."""
    v = ctx.sub()
    v.holes, v.substs = ctx.holes, ctx.substs
    v.helpers, v.roots = ctx.helpers, ctx.roots
    v.v2 = False
    return v


def is_successor(c, b) -> bool:
    """Whether c = b + 1, for terms that are polynomials in their other subterms."""
    def poly(t) -> dict:
        if isinstance(t, list) and t[0] == "Add":
            out: dict = {}
            for u in t[1:]:
                for k, v in poly(u).items():
                    out[k] = out.get(k, 0) + v
            return {k: v for k, v in out.items() if v}
        if isinstance(t, list) and t[0] == "Multiply":
            out = {(): Fraction(1)}
            for u in t[1:]:
                p, new = poly(u), {}
                for k, v in out.items():
                    for l, w in p.items():
                        m = tuple(sorted(k + l))
                        new[m] = new.get(m, 0) + v * w
                out = {k: v for k, v in new.items() if v}
            return out
        try:
            n = Fraction(str(t))
        except ValueError:
            if isinstance(t, list) and t[0] == "Power" and t[2] in (-1, "-1"):
                try:
                    return {(): 1 / Fraction(str(t[1]))}
                except ValueError:
                    pass
            return {(repr(t),): Fraction(1)}
        return {(): n} if n else {}
    return poly(c) == poly(["Add", b, "1"])


def is_three_f_two(upper, lower) -> bool:
    """Whether the parameters are (1, s, s; s + 1/2, s + 1)."""
    return (len(upper) == 3 and len(lower) == 2 and str(upper[0]) == "1" and upper[1] == upper[2]
            and is_successor(["Add", lower[0], ["Multiply", 1, ["Power", 2, -1]]], upper[1])
            and is_successor(lower[1], upper[1]))


def conv_v2(head: str, args: list, t, ctx: Ctx, in_result: bool, point):
    """Core v2 readings of a compound term, or None for the v1 reading."""
    c = lambda u: conv(u, ctx, in_result, point)  # noqa: E731
    if vname(head) in ctx.funcs:
        return ("fn", vname(head), [c(a) for a in args])
    if head == "Complex" and len(args) == 2:
        return chain("add", [c(args[0]), ("app2", "mul", c(args[1]), ("head", "nums1#i", []))])
    if head in ("IntPart", "FracPart") and len(args) == 1:
        # IntPart[u] is an integer k and FracPart[u] = u - k, where k depends on how u is
        # written; stated for every integer k (docs/core-v2.md, section 1)
        arg = c(args[0])
        if fn_at(arg, ctx.x):
            raise Unsupported(head, f"{head} of a wildcard that may depend on x (RUBI's rule has no "
                              "FreeQ test for it)")
        k = ctx.integer_part(arg)
        return k if head == "IntPart" else _add(arg, _mul(("int", -1), k))
    if head == "Gamma" and len(args) == 2:  # the upper incomplete gamma function
        return ("head", "rubi1#Gamma", [c(a) for a in args])
    if head in POINT_HEADS and len(args) == POINT_ARITY.get(head, 1):
        return ("head", POINT_HEADS[head], [c(a) for a in args])
    if head == "HypergeometricPFQ" and len(args) == 3:
        # The two lists one after the other, behind the number of upper parameters
        # (OSR/Heads/HypergeometricPFQ.lean, which defines it for p <= q and for one kind of 3F2).
        if not all(isinstance(a, list) and a and a[0] == "List" for a in args[:2]):
            raise Unsupported(head, f"{head} with parameters that are not written as lists")
        upper, lower = args[0][1:], args[1][1:]
        if len(upper) > len(lower) and not is_three_f_two(upper, lower):
            raise Unsupported(head, f"{head} with more upper than lower parameters")
        return ("head", "rubi1#" + head, [("int", len(upper))] + [c(a) for a in upper + lower + [args[2]]])
    if head == "Hypergeometric2F1" and len(args) == 4:
        # OSR/Heads/Hypergeometric2F1.lean defines it for c = b + 1 and c = a + 1
        if not (is_successor(args[2], args[1]) or is_successor(args[2], args[0])):
            raise Unsupported(head, f"{head}[a, b, c, z] with c neither a + 1 nor b + 1")
        return ("head", "rubi1#" + head, [c(a) for a in args])
    if head == "AppellF1" and len(args) == 6:
        # OSR/Heads/AppellF1.lean defines it for c = a + 1
        if not is_successor(args[3], args[0]):
            raise Unsupported(head, f"{head}[a, b1, b2, c, x, y] with c other than a + 1")
        return ("head", "rubi1#" + head, [c(a) for a in args])
    if head in ("PolynomialQuotient", "PolynomialRemainder") and len(args) == 3 and is_x(args[2], ctx):
        return ("bind", "rubi1#" + head, ctx.x, [c(args[0]), c(args[1])], [("var", ctx.x)])
    if head in ("Coeff", "Coefficient") and len(args) == 3 and is_x(args[1], ctx) and not (
            isinstance(args[0], str) and vname(args[0]) in ctx.linear):
        return ("bind", "rubi1#Coeff", ctx.x, [c(args[0])], [c(args[2])])
    if head in ("Expon", "Exponent") and len(args) == 2 and is_x(args[1], ctx):
        return ("bind", "rubi1#Expon", ctx.x, [c(args[0])], [])
    if head in EXPANSIONS:
        ctx.expansions.add(head)
        vals = [a for a in args if not is_x(a, ctx)]
        if head == "ExpandLinearProduct" and len(args) == 5:
            vals = args[:2]
        elif head in ("ExpandTrig", "ExpandTrigReduce", "ExpandTrigToExp") and len(args) in (2, 3):
            vals = args[:-1]
        elif len(vals) != 1:
            raise Unsupported(head, f"{head} with {len(args)} arguments")
        return chain("mul", [c(a) for a in vals])
    return rubi_shapes.convert(head, args, c) if ctx.shapes else None


def flatten_locals(R, ctx: Ctx, extra: list, pending: list):
    """Core v2: substitute the locals of With and Module anywhere in the result; a local bound to
    a residual integral becomes a marker (one shared hole); Condition only at the top."""

    def flat(t, top: bool):
        if not isinstance(t, list) or not t:
            return t
        h = t[0]
        if h in ("With", "Module") and len(t) == 3:
            sets = t[1][1:] if isinstance(t[1], list) and t[1][0] == "List" else None
            if sets is None or not all(isinstance(z, list) and z[0] == "Set" and len(z) == 3
                                       and isinstance(z[1], str) for z in sets):
                raise Unsupported(h, f"{h} with uninitialized locals")
            env = {}
            for z in sets:
                val = flat(z[2], False)
                if isinstance(val, list) and val and val[0] in ("Int", "IntHide"):
                    m = f"{MARKER}L{len(pending) + 1}"
                    pending.append((m, val))
                    env[vname(z[1])] = m
                elif contains_head(val, {"Int", "IntHide", "Unintegrable", "Subst"}):
                    raise Unsupported(h, f"a {h} local bound to a term containing an integral")
                else:
                    env[vname(z[1])] = val
            ctx.with_used = True
            return flat(subst_term(t[2], env), top)
        if h == "Condition" and len(t) == 3:
            if not top:
                raise Unsupported("Condition", "a condition below the top of the result")
            extra.append(t[2])
            return flat(t[1], top)
        if h in ("Block", "CompoundExpression"):
            raise Unsupported(h)
        return [h] + [flat(a, False) for a in t[1:]]

    return flat(R, True)


# Helpers that read their first arguments as functions of x (binder heads): a wildcard under them
# says nothing about whether it is a number.
X_BINDERS = {"Expon", "Exponent", "Coeff", "Coefficient", "PolynomialQuotient",
             "PolynomialRemainder", "D"}


NUMBER_BINDERS = X_BINDERS - {"PolynomialQuotient", "PolynomialRemainder", "D"}  # their values: numbers


def strip_binders(t, binders=X_BINDERS):
    if isinstance(t, list) and t:
        if isinstance(t[0], str) and t[0] in binders:
            # only Coeff's index k is a value
            return ["List"] + ([strip_binders(t[3], binders)]
                               if t[0] in ("Coeff", "Coefficient") and len(t) > 3 else [])
        return [strip_binders(a, binders) for a in t]
    return t


def find_funcs(P, constraints, ctx: Ctx) -> set:
    """Core v2: the wildcards of the pattern read as function metavariables: no FreeQ, not read
    as a polynomial, and in no numeric condition (a numeric condition only holds for numbers)."""
    names = set(pattern_atoms(P, {}))

    def heads(t):
        if isinstance(t, list):
            if isinstance(t[0], str) and is_pattern_atom(t[0]):
                names.add(vname(t[0]))
            for z in t[1:]:
                heads(z)
    heads(P)
    cand = names - ctx.freeq - set(ctx.linear) - {ctx.x}
    numeric, moving = set(), set()  # moving: under FreeQ of a compound term, so of x on its own
    # The clauses as stated: one with a test that is read as satisfied (EqQ[u, 1] || MatchQ[u, …])
    # is dropped and constrains nothing.
    st = CondState()
    st.v2 = True
    for clause in cnf(constraints, st):
        for h, *a in clause:
            if h in ("PolyQ", "ConstQ") or h in rubi_readings.PREDICATES:
                moving |= atoms(a, set())
                continue
            if h in ("EqQ", "NeQ") and ctx.x in atoms(strip_binders(a, NUMBER_BINDERS), set()):
                continue  # a comparison of functions of x
            numeric.update(atoms(strip_binders(a), set()))
    return (cand - numeric) | (cand & moving)


# -------------------------------------------------------------- conditions

NEGATE = {"EqQ": "NeQ", "NeQ": "EqQ", "LtQ": "GeQ", "GtQ": "LeQ", "GeQ": "LtQ", "LeQ": "GtQ",
          "IntegerQ": "NotIntegerQ", "NotIntegerQ": "IntegerQ", "PosQ": "NotPosQ", "NotPosQ": "PosQ",
          "NegQ": "NotNegQ", "NotNegQ": "NegQ"}
ALIASES = {"Greater": "GtQ", "Less": "LtQ", "GreaterEqual": "GeQ", "LessEqual": "LeQ",
           "Equal": "EqQ", "Unequal": "NeQ"}
LITERALS = {"EqQ", "NeQ", "GtQ", "LtQ", "GeQ", "LeQ", "IntegerQ", "NotIntegerQ", "RationalQ",
            "PosQ", "NegQ", "NotPosQ", "NotNegQ", "Defined"}


def contains_head(t, heads) -> bool:
    if isinstance(t, list):
        return t[0] in heads or any(contains_head(a, heads) for a in t[1:])
    return isinstance(t, str) and t in heads


def count_symbol(t, name: str) -> int:
    if isinstance(t, list):
        return sum(count_symbol(a, name) for a in t[1:])
    return 1 if isinstance(t, str) and vname(t) == name and not is_pattern_atom(t) else 0


def is_heuristic(c) -> bool:
    return isinstance(c, list) and (c[0] in HEURISTIC or contains_head(c, {"LeafCount"}))


class CondState:
    def __init__(self):
        self.independent: set[str] = set()
        self.heuristics: list = []
        self.numeric_vars: set[str] = set()
        self.signs = False
        self.undecided: list = []
        self.options: list = []
        self.form_tests: list = []
        self.v2 = False
        self.syntactic: list = []
        self.integrability: list = []
        self.inlined: list = []


def reduced(clauses: list) -> list:
    """The clauses without repeated literals, without those that hold for all numbers, and without
    those another clause implies."""
    def opposite(l):
        if l[0] in ("GtQ", "LtQ", "GeQ", "LeQ", "RationalQ"):  # false, both of them, on some values
            return None
        return [NEGATE[l[0]], *l[1:]] if l[0] in NEGATE else None
    sets_: list[dict] = []
    for cl in clauses:
        lits = {repr(l): l for l in cl}
        if not any(repr(opposite(l)) in lits for l in cl):
            sets_.append(lits)
    out: list[dict] = []
    for cl in sorted(sets_, key=len):
        if not any(o.keys() <= cl.keys() for o in out):
            out.append(cl)
    keep = [cl for cl in sets_ if any(cl is o for o in out)]
    return [list(cl.values()) for cl in keep]


def cnf(constraints, st: CondState):
    """Constraints -> clauses of literals [head, args...] (conjunctive normal form)."""

    def lit_vars(a):
        out = set()

        def walk(t):
            if isinstance(t, list):
                for z in t[1:]:
                    walk(z)
            elif isinstance(t, str) and not t[0].isdigit():
                out.add(vname(t))
        walk(a)
        return out

    def norm(c, neg=False, top=True):
        if not isinstance(c, list) or not c:
            if c == "True":
                return [] if not neg else [[]]
            if c == "False":
                return [[]] if not neg else []
            raise Unsupported(str(c), "a condition that is not a predicate")
        h, a = c[0], c[1:]
        h = ALIASES.get(h, h)
        if is_heuristic(c):
            st.heuristics.append(c)
            return []  # read as satisfied, whatever its polarity
        if h in FORM_TESTS:
            st.form_tests.append(c)
            return []  # read as satisfied, whatever its polarity
        if h == "TrueQ" and len(a) == 1 and a[0] in OPTIONS:
            st.options.append(c)
            return []  # a user option: read as satisfied, whatever its polarity
        if st.v2 and h in GUARDS:
            st.syntactic.append(c)
            return []
        if st.v2 and h in INTEGRABILITY:
            st.integrability.append(c)
            return []  # a guard: read as satisfied, whatever its polarity
        if h == "AboveQ":  # PosQ[u] is AboveQ[u, 0], NegQ[u] is AboveQ[0, u]
            st.undecided.append(["PosQ" if a[1] == 0 else "NegQ", *a])
        if st.v2 and h in rubi_readings.PREDICATES and not neg:
            return [[c]]
        if st.v2 and h in ("PolyQ", "PolynomialQ"):
            if neg:
                raise Unsupported(h, f"Not[{h}]")
            if h == "PolyQ" and len(a) == 3 and top:
                # inlined from data/vendor/rubi/IntegrationUtilityFunctions.m:
                # PolyQ[u, x, n] := PolyQ[u, x] && EqQ[Exponent[u, x], n] && NeQ[Coefficient[u, x, n], 0]
                st.inlined.append(c)
                return [[["PolyQ", a[0], a[1]]], [["EqQ", ["Expon", a[0], a[1]], a[2]]],
                        [["NeQ", ["Coeff", a[0], a[1], a[2]], 0]]]
            if len(a) != 2:
                raise Unsupported(h, f"{h} with {len(a)} arguments")
            return [[["PolyQ", a[0], a[1]]]]
        if h in {"LtQ", "LeQ", "GtQ", "GeQ"} and len(a) == 3:
            return norm(["And", [h, a[0], a[1]], [h, a[1], a[2]]], neg, top)
        if h in ("EqQ", "NeQ", "GtQ", "LtQ", "GeQ", "LeQ", "IGtQ", "ILtQ", "IGeQ", "ILeQ") and len(a) != 2:
            raise Unsupported(h, f"{h} with {len(a)} arguments")
        if h == "Not":
            if len(a) != 1:
                raise Unsupported("Not")
            return norm(a[0], not neg, False)
        if h == "FreeQ":
            if not top or neg:
                raise Unsupported("FreeQ", "FreeQ under Or or Not")
            vs = a[0][1:] if isinstance(a[0], list) and a[0][0] == "List" else [a[0]]
            if not all(isinstance(v, str) for v in vs):
                if not st.v2:
                    raise Unsupported("FreeQ", "FreeQ of a compound term")
                st.independent.update(vname(v) for v in vs if isinstance(v, str))
                return [[["ConstQ", v]] for v in vs if not isinstance(v, str)]
            st.independent.update(vname(v) for v in vs)
            return []
        if h not in ("And", "Or", "Not"):
            for z in a:
                st.numeric_vars |= lit_vars(z)
        if h == "IGtQ":
            return norm(["And", ["IntegerQ", a[0]], ["GtQ", a[0], a[1]]], neg, top)
        if h == "ILtQ":
            return norm(["And", ["IntegerQ", a[0]], ["LtQ", a[0], a[1]]], neg, top)
        if h == "IGeQ":
            return norm(["And", ["IntegerQ", a[0]], ["GeQ", a[0], a[1]]], neg, top)
        if h == "ILeQ":
            return norm(["And", ["IntegerQ", a[0]], ["LeQ", a[0], a[1]]], neg, top)
        if h == "IntegersQ" or (h == "IntegerQ" and len(a) != 1):
            return norm(["And"] + [["IntegerQ", z] for z in a], neg, top)
        if h == "RationalQ" and len(a) != 1:
            return norm(["And"] + [["RationalQ", z] for z in a], neg, top)
        if h == "FractionQ":
            return norm(["And"] + [x for z in a for x in (["RationalQ", z], ["Not", ["IntegerQ", z]])], neg, top)
        if h == "HalfIntegerQ":
            return norm(["And"] + [x for z in a for x in
                                   (["IntegerQ", ["Multiply", 2, z]], ["Not", ["IntegerQ", z]])], neg, top)
        if h in ("And", "Or"):
            if (h == "And") != neg:
                return [cl for z in a for cl in norm(z, neg, top and not neg)]
            acc = [[]]
            for z in a:
                acc = [x + y for x in acc for y in norm(z, neg, False)]
                if len(acc) > MAX_CLAUSES:
                    acc = reduced(acc)
                if len(acc) > MAX_REDUCED:
                    raise Unsupported("Or", "a condition whose normal form is too large")
            return acc
        if h in LITERALS and len(a) in (1, 2):
            if h in ("PosQ", "NegQ"):
                st.signs = True
            if h in ("PosQ", "NegQ") or (neg and h in ("GtQ", "LtQ", "GeQ", "LeQ")):
                st.undecided.append(["Not", c] if neg else c)
            if neg:
                if h == "RationalQ":
                    if st.v2:
                        return [[["NotRationalQ"] + list(a)]]
                    raise Unsupported("Not[RationalQ]", "an irrationality condition")
                return [[[NEGATE[h]] + list(a)]]
            return [[[h] + list(a)]]
        raise Unsupported(h, f"the predicate {h}")

    clauses = []
    for con in constraints:
        clauses += norm(con)
    return clauses


def poly_coeffs(e: tuple, x: str) -> list | None:
    """The coefficients of e as a polynomial in x (sums, products, natural powers), or None."""
    if x not in expr_vars(e):
        return [e]
    k = e[0]
    if k == "var":
        return [("int", 0), ("int", 1)]
    if k == "app2" and e[1] in ("add", "mul"):
        a, b = poly_coeffs(e[2], x), poly_coeffs(e[3], x)
        if a is None or b is None:
            return None
        if e[1] == "add":
            n = max(len(a), len(b))
            a, b = a + [("int", 0)] * (n - len(a)), b + [("int", 0)] * (n - len(b))
            return [_add(p, q) for p, q in zip(a, b)]
        return _poly_mul(a, b)
    if k == "pow" and e[2][0] == "int" and e[2][1] >= 0:
        out = [("int", 1)]
        for _ in range(e[2][1]):
            out = _poly_mul(out, poly_coeffs(e[1], x))
        return out
    return None


def _poly_mul(a, b):
    if a is None or b is None:
        return None
    out = [("int", 0)] * (len(a) + len(b) - 1)
    for i, p in enumerate(a):
        for j, q in enumerate(b):
            out[i + j] = _add(out[i + j], _mul(p, q))
    return out


def identity_conds(h: str, l: tuple, r: tuple, ctx: Ctx) -> list:
    """Second batch: EqQ or NeQ between terms that depend on x (through a variable read as a
    polynomial) compares them as functions of x, as Mathematica's PossibleZeroQ of the difference
    does; for polynomials that is a comparison of coefficients, each read on values."""
    a, b = poly_coeffs(l, ctx.x), poly_coeffs(r, ctx.x)
    if a is None or b is None:
        raise Unsupported("condition", f"a condition on {ctx.x}, which is not a free parameter")
    n = max(len(a), len(b))
    a, b = a + [("int", 0)] * (n - len(a)), b + [("int", 0)] * (n - len(b))
    pairs = [(p, q) for p, q in zip(a, b) if p != q]
    ctx.features.add("identity")
    if not pairs:
        raise Unsupported("condition", "a comparison of identical polynomials")
    return [("eq" if h == "EqQ" else "ne", p, q) for p, q in pairs]


def total(e: tuple, x: str, naturals: set) -> bool:
    """Whether e is defined at every x (given that its parameters are): sums, products, natural
    powers (`naturals`: the exponents known to be natural numbers) and entire functions.  A
    function metavariable counts as total; a condition on it then also says that it is defined
    everywhere."""
    if e[0] == "bind" and e[1] in ("rubi1#PolynomialQuotient", "rubi1#PolynomialRemainder"):
        return True
    if e[0] == "bind" and e[1] == "calculus1#diff":
        return all(total(b, x, naturals) for b in e[3])
    if x not in expr_vars(e) or e[0] in ("var", "fn"):
        return True
    if e[0] == "app1":
        return e[1] in ("exp", "sin", "cos", "sinh", "cosh", "neg") and total(e[2], x, naturals)
    if e[0] == "app2":
        return e[1] in ("add", "sub", "mul") and total(e[2], x, naturals) and total(e[3], x, naturals)
    if e[0] == "pow":
        if x in expr_vars(e[2]):
            return x not in expr_vars(e[1]) and total(e[2], x, naturals)
        n = closed_value(e[2])
        return total(e[1], x, naturals) and (e[2] in [("var", v) for v in naturals]
                                             or n is not None and n.denominator == 1 and n >= 0)
    return False


def _inverse(e: tuple) -> tuple:
    return e[1] if e[0] == "pow" and e[2] == ("int", -1) else ("pow", e, ("int", -1))


def natural_test(conds: list):
    """The test whether the conditions make an exponent a natural number."""
    whole = [c[1] for c in conds if c[0] == "int"]
    known = [e for e in whole if any(
        c[0] in ("gt", "ge") and c[1] == e and closed_value(c[2]) is not None
        and closed_value(c[2]) >= (-1 if c[0] == "gt" else 0) for c in conds)]
    # m / 2 a natural number makes m one
    known += [e[2] for e in known if e[0] == "app2" and e[1] == "mul"
              and (n := closed_value(_inverse(e[3]))) is not None and n > 0 and n.denominator == 1]

    def natural(e) -> bool:
        n = closed_value(e)
        if n is not None:
            return n.denominator == 1 and n >= 0
        if e in known or (e[0] == "bind" and e[1] == "rubi1#Expon"):
            return True
        if e[0] == "app2" and e[1] in ("add", "mul"):
            return natural(e[2]) and natural(e[3])
        return False
    return natural


def polynomial(e, x: str, natural, polys: set) -> bool:
    """Whether e is written as a polynomial in x (`polys`: the functions with a PolyQ condition)."""
    if x not in expr_vars(e) or e == ("var", x):
        return True
    if e[0] == "fn":
        return e[1] in polys and len(e[2]) == 1 and polynomial(e[2][0], x, natural, polys)
    if e[0] == "app2":
        return e[1] in ("add", "sub", "mul") and all(polynomial(z, x, natural, polys) for z in e[2:4])
    if e[0] == "pow":
        return natural(e[2]) and polynomial(e[1], x, natural, polys)
    if e[0] == "bind":
        return e[1] in ("rubi1#PolynomialQuotient", "rubi1#PolynomialRemainder", "calculus1#diff") \
            and e[4] == [("var", x)] and all(polynomial(z, x, natural, polys) for z in e[3])
    return False


def check_polynomials(conds: list, terms: list, x: str) -> None:
    """RUBI's Coeff, Expon, PolynomialQuotient and PolynomialRemainder are read on polynomials; a
    rule that applies them to another function (a negative power of d + e x) would have a result
    that OSR never defines."""
    natural = natural_test(conds)
    polys = {c[3][0][1] for c in conds if c[0] == "pred" and c[1] == "rubi1#PolyQ" and c[3][0][0] == "fn"}
    for e in terms + [z for c in conds for z in cond_exprs(c)]:
        for t in subterms(e):
            if t[0] == "bind" and t[1].startswith("rubi1#") and t[1] != "rubi1#PolyQ" and not all(
                    polynomial(z, t[2], natural, polys) for z in t[3]):
                raise Unsupported(t[1].split("#")[1], t[1].split("#")[1] + " of a term the conditions "
                                  "do not make a polynomial")


def check_total(conds: list, x: str) -> None:
    """Refuse a comparison of functions of x (osr1#identity, osr1#constant: at every x) that would
    exclude the instances RUBI applies the rule to, because a side is undefined somewhere."""
    natural = natural_test(conds)
    naturals = {c[1][1] for c in conds if c[0] == "int" and c[1][0] == "var" and natural(c[1])}
    for c in conds:
        if c[0] == "or":
            for z in c[1:]:
                check_total([z], x)
        elif c[0] == "pred" and c[1] in ("osr1#identity", "osr1#constant"):
            # Constant by a sum only: v (a + b x) constant at every x would force v = 0.
            if not all(total(e, x, naturals) for e in c[3]) or (
                    c[1] == "osr1#constant" and any(
                        t[0] == "app2" and t[1] == "mul" and x in expr_vars(t[2])
                        and x in expr_vars(t[3]) for e in c[3] for t in subterms(e))):
                raise Unsupported("EqQ" if c[1] == "osr1#identity" else "FreeQ",
                                  "a condition on functions of x that are not defined at every x; "
                                  "OSR reads it at every x, which would exclude instances RUBI "
                                  "applies the rule to")


def literal(lit, ctx: Ctx) -> tuple:
    h, a = lit[0], lit[1:]
    c = lambda t: conv(t, ctx, False)  # noqa: E731
    zero = ("int", 0)
    if h == "PolyQ":
        if not is_x(a[1], ctx):
            raise Unsupported("PolyQ", "PolyQ in a term other than the variable")
        return ("pred", "rubi1#PolyQ", ctx.x, [c(a[0])], [])
    if h == "NotRationalQ":
        return ("nrat", c(a[0]))
    if h in rubi_readings.PREDICATES:
        fs = a[:-1] if h == "PiecewiseLinearQ" else a
        if h == "PiecewiseLinearQ" and len(fs) > 1:  # the head is for one function
            raise Unsupported("PiecewiseLinearQ", "the readings write one condition per function")
        return ("pred", rubi_readings.PREDICATES[h], ctx.x, [c(f) for f in fs], [])
    if h == "ConstQ":
        return ("pred", "osr1#constant", ctx.x, [c(a[0])], [])
    if ctx.v2 and h in ("EqQ", "NeQ"):
        l, r = c(a[0]), c(a[1])
        if ctx.x in expr_vars(l) + expr_vars(r):
            if h == "EqQ" and ctx.agree and not (total(l, ctx.x, set()) and total(r, ctx.x, set())):
                return ("pred", "osr1#agree", ctx.x, [l, r], [])
            if h == "EqQ":
                return ("pred", "osr1#identity", ctx.x, [l, r], [])
            if ctx.linear:
                try:
                    acc = None
                    for cond in identity_conds(h, l, r, ctx):
                        acc = cond if acc is None else ("or", acc, cond)
                    return acc
                except Unsupported:
                    pass
            raise Unsupported("NeQ", "NeQ between functions of x (its negation of an identity is "
                              "not a condition core v2 has)")
    if h == "NeQ" and ctx.linear:
        l, r = c(a[0]), c(a[1])
        if ctx.x in expr_vars(l) + expr_vars(r):
            acc = None
            for cond in identity_conds(h, l, r, ctx):
                acc = cond if acc is None else ("or", acc, cond)
            return acc
    if h == "NeQ": return ("ne", c(a[0]), c(a[1]))
    if h == "EqQ": return ("eq", c(a[0]), c(a[1]))
    if h == "GtQ": return ("gt", c(a[0]), c(a[1]))
    if h == "LtQ": return ("gt", c(a[1]), c(a[0]))
    if h == "GeQ": return ("ge", c(a[0]), c(a[1]))
    if h == "LeQ": return ("ge", c(a[1]), c(a[0]))
    if h == "IntegerQ": return ("int", c(a[0]))
    if h == "NotIntegerQ": return ("nint", c(a[0]))
    if h == "RationalQ": return ("rat", c(a[0]))
    if h == "Defined": return ("defined", c(a[0]))
    if h == "PosQ": return ("gt", c(a[0]), zero)
    if h == "NegQ": return ("gt", zero, c(a[0]))
    if h == "NotPosQ": return ("ge", zero, c(a[0]))
    if h == "NotNegQ": return ("ge", c(a[0]), zero)
    raise Unsupported(h)


def clause_conds(cl, ctx) -> list:
    if len(cl) == 1 and cl[0][0] == "EqQ" and ctx.linear:
        l, r = conv(cl[0][1], ctx, False), conv(cl[0][2], ctx, False)
        if ctx.x in expr_vars(l) + expr_vars(r):
            try:
                return identity_conds("EqQ", l, r, ctx)
            except Unsupported:
                if not ctx.v2:
                    raise
    acc = literal(cl[0], ctx)
    for lit in cl[1:]:
        acc = ("or", acc, literal(lit, ctx))
    return [acc]


# ------------------------------------------------------------------ rules

def children(e) -> list:
    """The subexpressions of a core v2 node (head, fn: arguments; bind: bodies, then arguments)."""
    if e[0] in ("head", "fn"):
        return list(e[2])
    if e[0] == "bind":
        return list(e[3]) + list(e[4])
    return []


def expr_vars(e, out=None) -> list:
    out = [] if out is None else out
    if e[0] in ("head", "fn"):
        for a in e[2]:
            expr_vars(a, out)
    elif e[0] == "bind":
        for b in e[3]:
            for v in expr_vars(b):
                if v != e[2] and v not in out:
                    out.append(v)
        for a in e[4]:
            expr_vars(a, out)
    elif e[0] == "var":
        if e[1] not in out:
            out.append(e[1])
    elif e[0] == "app1":
        expr_vars(e[2], out)
    elif e[0] == "app2":
        expr_vars(e[2], out)
        expr_vars(e[3], out)
    elif e[0] == "pow":
        expr_vars(e[1], out)
        expr_vars(e[2], out)
    return out


def cond_exprs(c) -> list:
    """The expressions of a condition (a predicate head as its binder form)."""
    if c[0] == "or":
        return cond_exprs(c[1]) + cond_exprs(c[2])
    if c[0] == "pred":
        return [("bind",) + tuple(c[1:])]
    return list(c[1:])


def expr_heads(e, out: set) -> set:
    if e[0] in ("head", "bind"):
        out.add(e[1])
    for z in children(e):
        expr_heads(z, out)
    if e[0] == "app1":
        expr_heads(e[2], out)
    elif e[0] in ("app2",):
        expr_heads(e[2], out)
        expr_heads(e[3], out)
    elif e[0] == "pow":
        expr_heads(e[1], out)
        expr_heads(e[2], out)
    return out


def cond_vars(c, out=None) -> list:
    out = [] if out is None else out
    if c[0] == "pred":
        expr_vars(("bind",) + tuple(c[1:]), out)
    elif c[0] == "or":
        cond_vars(c[1], out)
        cond_vars(c[2], out)
    else:
        for e in c[1:]:
            expr_vars(e, out)
    return out


def expr_ops(e, out: set) -> set:
    for z in children(e):
        expr_ops(z, out)
    if e[0] == "app1":
        out.add(e[1])
        expr_ops(e[2], out)
    elif e[0] == "app2":
        out.add(e[1])
        expr_ops(e[2], out)
        expr_ops(e[3], out)
    elif e[0] == "pow":
        out.add("pow")
        expr_ops(e[1], out)
        expr_ops(e[2], out)
    return out


def closed_value(e):
    """Exact rational value of a closed arithmetic expression, or None."""
    from fractions import Fraction
    if e[0] == "int":
        return Fraction(e[1])
    if e[0] == "app2" and e[1] in ("add", "mul"):
        a, b = closed_value(e[2]), closed_value(e[3])
        if a is None or b is None:
            return None
        return a + b if e[1] == "add" else a * b
    if e[0] == "pow":
        a, b = closed_value(e[1]), closed_value(e[2])
        if a is None or b is None or b.denominator != 1 or (a == 0 and b < 0):
            return None
        return a ** int(b)
    return None


def fractional_exponents(e, out: list) -> list:
    """Closed non-integer exponents of powers in e."""
    for z in children(e):
        fractional_exponents(z, out)
    if e[0] == "pow":
        v = closed_value(e[2])
        if v is not None and v.denominator != 1:
            out.append(str(v))
        fractional_exponents(e[1], out)
        fractional_exponents(e[2], out)
    elif e[0] == "app1":
        fractional_exponents(e[2], out)
    elif e[0] == "app2":
        fractional_exponents(e[2], out)
        fractional_exponents(e[3], out)
    return out


def exponent_vars(e, out: set) -> set:
    for z in children(e):
        exponent_vars(z, out)
    if e[0] == "pow":
        out |= set(expr_vars(e[2]))
        exponent_vars(e[1], out)
    elif e[0] == "app1":
        exponent_vars(e[2], out)
    elif e[0] == "app2":
        exponent_vars(e[2], out)
        exponent_vars(e[3], out)
    return out


def atoms(t, out: set) -> set:
    if isinstance(t, list):
        for z in t:
            atoms(z, out)
    elif isinstance(t, str):
        out.add(vname(t))
    return out


def pattern_atoms(t, out: dict) -> dict:
    """The pattern atoms of t (`v_`, `v.`, `v_.`, `x_symbol`), by variable name."""
    if isinstance(t, list):
        for z in t[1:]:
            pattern_atoms(z, out)
    elif is_pattern_atom(t):
        out.setdefault(vname(t), set()).add(t)
    return out


def linear_variables(P, constraints: list, R, ctx: Ctx) -> list:
    """Second batch: a top-level LinearQ[v, x] (or LinearQ[{u, v, …}, x]) on a wildcard `v_` of
    the pattern.

    Rubi's LinearQ[v, x] is PolyQ[v, x, 1]: v is a polynomial in x of degree 1 whose coefficient
    of x is nonzero. Every such v has the value v0 + v1 x with v0, v1 free of x and v1 ≠ 0, and
    the integrand and the result depend on v only through its value, so v is read as
    v0 + v1 x with two new independent metavariables and the condition v1 ≠ 0 (read on values,
    as NeQ is). Returns the constraints without the LinearQ tests, with the new ones."""
    x = ctx.x
    freeq = set()
    for c in constraints:
        if isinstance(c, list) and c and c[0] == "FreeQ":
            vs = c[1][1:] if isinstance(c[1], list) and c[1][0] == "List" else [c[1]]
            freeq |= {vname(v) for v in vs if isinstance(v, str)}
    ctx.freeq = set(freeq)
    pats = pattern_atoms(P, {})
    used = atoms([P, constraints, R], set())
    out, extra = [], []
    for c in constraints:
        head = c[0] if isinstance(c, list) and c else None
        if not (head in POLY_TESTS and len(c) == 3 and is_x(c[2], ctx)):
            out.append(c)
            continue
        degree = POLY_TESTS[head]
        vs = c[1][1:] if isinstance(c[1], list) and c[1][0] == "List" else [c[1]]
        if not all(isinstance(v, str) for v in vs):
            raise Unsupported(head, f"{head} of a compound term")
        for v in vs:
            n = vname(v)
            # a wildcard of the pattern standing for any expression: `v_`, no default, no head
            if pats.get(n) != {n + "_"} or n in freeq or n in ctx.linear or n == x:
                raise Unsupported(head, f"{head} of a term that is not a plain wildcard")
            k = 0
            while True:
                cs = [f"{n}{'' if k == 0 else k}{i}" for i in range(degree + 1)]
                if not used & set(cs):
                    break
                k += 1
            used |= set(cs)
            ctx.linear[n] = cs
            extra += [["FreeQ", ["List"] + cs, x], ["NeQ", cs[degree], 0]]
            if head == "QuadraticQ":
                # not a monomial c x^2: Not[Coefficient[v, x, 0] === 0 && Coefficient[v, x, 1] === 0]
                extra.append(["Or", ["NeQ", cs[0], 0], ["NeQ", cs[1], 0]])
        ctx.features.add(head)
    return out + extra


def subst_pattern(t, v: str, e):
    """Replace the pattern atom `v_` in t."""
    if isinstance(t, list):
        return [t[0]] + [subst_pattern(a, v, e) for a in t[1:]]
    return e if t == v + "_" else t


def tied_variables(P, constraints: list, R, ctx: Ctx):
    """EqQ[v, e] on a wildcard `v_` of the pattern, with e in the variables that LinearQ reads: v is
    then e, as a function of x, so it is replaced by e and the condition is dropped.  (Read as a
    number independent of x, v would contradict the condition that the coefficient of x in e is
    not 0.)  Returns the pattern, constraints and result without such v, and [(v, e, condition)]."""
    pats, tied = pattern_atoms(P, {}), []

    def side(v, e) -> bool:
        return (isinstance(v, str) and pats.get(vname(v)) == {vname(v) + "_"}
                and vname(v) not in ctx.freeq | set(ctx.linear) | {ctx.x}
                and bool({vname(a) for a in atoms(e, set())} & set(ctx.linear)))

    for c in constraints:
        if not (isinstance(c, list) and len(c) == 3 and c[0] == "EqQ"):
            continue
        for v, e in ((c[1], c[2]), (c[2], c[1])):
            if side(v, e) and vname(v) not in {t[0] for t in tied}:
                tied.append((vname(v), e, c))
                break
    constraints = [c for c in constraints if not any(c is t[2] for t in tied)]
    for v, e, _ in tied:
        constraints = [subst_term(k, {v: e}) for k in constraints]
        P, R = subst_pattern(P, v, e), subst_term(R, {v: e})
    return P, constraints, R, tied


def translate(pattern: str, conditions: str, result: str, v2: bool = False,
              shapes: bool = False, earlier: tuple | None = None, nonzero: bool = False,
              readings: str = "", tests: bool = True) -> dict:
    """One rule of the vendored lists -> rule data, or Unsupported.  With `v2`, the core v2
    readings (docs/core-v2.md) are used as well; with `shapes`, also those of Rubi's structural
    tests (scripts/rubi_shapes.py), and with `readings`, the rule's legacy id, those of
    scripts/rubi_readings.py.  Every rule gets the conditions of `rubi_shapes.nonzero`
    (`nonzero`, set here), and `earlier`, its `case_condition`.  (The older rules that were
    proved without these conditions keep their stronger statements: scripts/nonzero.)"""
    P = si.parse_full_form(pattern)
    C = si.parse_full_form(conditions)
    R = si.parse_full_form(result)
    if not (isinstance(P, list) and P[0] == "Int" and len(P) == 3 and isinstance(P[2], str)):
        raise Unsupported("pattern", "the pattern is not Int[F, x]")
    x = vname(P[2])
    ctx = Ctx(x)
    ctx.v2 = v2
    ctx.used = atoms([P, C, R], set())
    st = CondState()
    st.v2 = v2
    constraints = list(C[1:]) if isinstance(C, list) and C and C[0] == "List" else [C]
    rubi_constraints = constraints
    shaped = (rubi_readings.apply(P, constraints, R, x, Unsupported, readings, tests) if readings
              else rubi_shapes.apply(P, constraints, R, x, Unsupported) if shapes else None)
    ctx.agree = bool(readings)
    if shaped:
        ctx.shapes = True
        P, constraints, R = shaped.P, shaped.cs, shaped.R
        ctx.with_used = shaped.with_used
        ctx.used |= shaped.used
    rubi_pattern, conditions_nz, nonzero_notes = si.parse_full_form(pattern), [], []
    constraints = linear_variables(P, constraints, R, ctx)
    P, constraints, R, tied = tied_variables(P, constraints, R, ctx)
    # With[{q = e, …}, body] and Condition[body, c] in the result
    extra = []
    pending: list = []
    if v2:
        ctx.funcs = find_funcs(P, constraints, ctx)
        if shaped:
            ctx.funcs |= shaped.functions | shaped.witnesses
    if nonzero or not v2:
        conditions_nz, nonzero_notes = rubi_shapes.nonzero(rubi_pattern, P, constraints, R, x,
                                                           ctx.funcs, ctx.linear)
        constraints = constraints + conditions_nz
    if earlier:
        constraints = constraints + [si.parse_full_form(earlier[0])]
    if v2:
        R = flatten_locals(R, ctx, extra, pending)
    while not v2 and isinstance(R, list) and R and R[0] in ("With", "Condition"):
        if R[0] == "Condition":
            extra.append(R[2])
            R = R[1]
            continue
        sets = R[1][1:] if isinstance(R[1], list) and R[1][0] == "List" else None
        if sets is None or not all(isinstance(s, list) and s[0] == "Set" and len(s) == 3 for s in sets):
            raise Unsupported("With", "With with uninitialized locals")
        env = {vname(s[1]): s[2] for s in sets}
        for k, v in env.items():
            if contains_head(v, {"Int", "IntHide", "Unintegrable", "Subst"}) and count_symbol(R[2], k) > 1:
                what = "IntHide" if contains_head(v, {"IntHide"}) else "With"
                raise Unsupported(what, "an antiderivative bound by With and used more than once, "
                                  "which v1 residual integrals cannot share")
        R = subst_term(R[2], env)
        extra = [subst_term(c, env) for c in extra]
        ctx.with_used = True
    if contains_head(R, {"With", "Module", "Block"}):
        raise Unsupported("Module" if contains_head(R, {"Module"}) else "With", "a local constant below the top")
    body = conv(P[1], ctx, False)
    for m, val in pending:
        # a local bound to a residual integral: one hole, shared by every use
        if not (len(val) == 3 and isinstance(val[2], str) and vname(val[2]) == x):
            raise Unsupported("IntHide", "a local bound to an integral in another variable")
        inner = ctx.sub()
        h = conv(val[1], inner, False)
        ctx.helpers |= inner.helpers
        ctx.roots |= inner.roots
        ctx.markers[m] = ctx.hole(h)[1]
    clauses = cnf(constraints + extra, st)
    if st.options:
        ctx.features.add("option")
    if st.form_tests:
        ctx.features.add("form test")
    conds = [cond for cl in clauses for cond in clause_conds(cl, ctx)]
    res = conv(R, ctx, True)
    conds += [("int", ("fn", name, [arg])) for name, arg in ctx.integer_parts.values()]
    # independence
    indep = set(st.independent) - {x}
    declared_by_freeq = set(indep)
    body_vars = expr_vars(body)
    # Following the earlier transcriptions, every metavariable of the pattern is
    # independent of x: a variable with conditions because they only hold for
    # numbers, any other one as a restriction of the rule to its instances free
    # of x (recorded in a finding).
    numeric_extra = sorted((st.numeric_vars & set(body_vars)) - indep - {x})
    indep |= set(numeric_extra)
    eq_extra = sorted(v for v in body_vars if v != x and v not in indep)
    indep |= set(eq_extra)
    # A name of the FreeQ list that the pattern does not bind is left out if nothing uses it (C in
    # 1.2.1.7 #34, #37); if something does, the rule has no reading.
    unbound = sorted(v for v in indep if v not in body_vars)
    holes_vars = {v for _, e in ctx.holes + ctx.substs for v in expr_vars(e)}
    for v in unbound:
        if v in expr_vars(res) or v in holes_vars or any(v in cond_vars(c) for c in conds):
            raise Unsupported("unbound symbol", f"the rule uses {v}, which the pattern does not bind")
    indep -= set(unbound)
    for c in conds:
        for v in cond_vars(c):
            if v not in indep:
                raise Unsupported("condition", f"a condition on {v}, which is not a free parameter")
    holes = [h for h, _ in ctx.holes]
    for v in expr_vars(res):
        if v != x and v not in body_vars and v not in holes:
            raise Unsupported("unbound symbol", f"the result names {v}, which the pattern does not bind")
    shared = False
    for i, (_, H) in enumerate(ctx.holes):
        for v in expr_vars(H):
            if v in holes[:i]:
                shared = True
            elif v != x and v not in indep:
                raise Unsupported("unbound symbol", f"a residual integrand names {v}")
    for _, g in ctx.substs:
        for v in expr_vars(g):
            if v != x and v not in indep:
                raise Unsupported("unbound symbol", f"a substitution names {v}")
    if x in holes:
        raise Unsupported("hole name")
    for h in holes:
        if h in body_vars:
            raise Unsupported("hole name", f"the pattern uses the name {h}")
    shape = "antideriv" if not holes else ("antiderivSubst" if ctx.substs else "antiderivRec")
    if shared:
        if ctx.substs:
            raise Unsupported("Subst", "a substitution together with shared residual integrals")
        shape = "antiderivShared"
    if v2:
        check_total(conds, x)
        check_polynomials(conds, [res] + [H for _, H in ctx.holes] + [g for _, g in ctx.substs], x)
        for h, _ in ctx.substs:
            if fn_at(dict(ctx.holes)[h], x, shaped.functions if shaped else ()):
                raise Unsupported("Subst", "a wildcard that may depend on x inside a substituted "
                                  "integral (RUBI's rule has no FreeQ test for it)")
        check_rational(conds, [res] + [H for _, H in ctx.holes] + [g for _, g in ctx.substs])
    # optional wildcards, in pattern order
    optional = []

    def collect_opt(t):
        if isinstance(t, list):
            for z in t[1:]:
                collect_opt(z)
        elif isinstance(t, str) and t.endswith(".") and vname(t) not in optional:
            optional.append(vname(t))
    collect_opt(P[1])
    ops = set()
    for e in [body, res] + [H for _, H in ctx.holes] + [g for _, g in ctx.substs]:
        expr_ops(e, ops)
    for c in conds:
        for e in cond_exprs(c):
            expr_ops(e, ops)
    heads: set = set()
    for e in [body, res] + [H for _, H in ctx.holes] + [g for _, g in ctx.substs] + [
            e for c in conds for e in cond_exprs(c)]:
        expr_heads(e, heads)
    head_order = list(HEADS)
    heads_used = sorted(heads, key=head_order.index)
    if v2 and not nonzero:
        return translate(pattern, conditions, result, v2, shapes, earlier, nonzero=True, readings=readings,
                         tests=tests)
    domains = [d for d in ("real", "complex") if all(d in HEADS[h][2] for h in heads_used)]
    if not domains:
        raise Unsupported("domains", "heads with no domain in common: " + ", ".join(heads_used))
    funcs_used = sorted(f for f in ctx.funcs if any(
        _uses_fn(e, f) for e in [body, res] + [H for _, H in ctx.holes]
        + [e for c in conds for e in cond_exprs(c)]))
    frac = sorted(set(fractional_exponents(body, [])))
    nint_exp = sorted({v for cl in clauses for lit in cl if lit[0] == "NotIntegerQ"
                       for v in expr_vars(conv(lit[1], ctx.sub(), False))} & exponent_vars(body, set()))
    independent = [v for v in body_vars if v in indep and v != x]
    return {
        "x": x, "body": body, "result": res, "integrals": ctx.holes, "substs": ctx.substs,
        "conditions": conds, "independent": independent, "shape": shape,
        "numeric_independent": [v for v in numeric_extra if v in body_vars],
        "eq_independent": eq_extra, "unbound": unbound, "optional": optional, "helpers": sorted(ctx.helpers),
        "roots": sorted(ctx.roots), "with": ctx.with_used,
        "heuristics": st.heuristics, "signs": st.signs, "undecided": st.undecided,
        "options": st.options, "form_tests": st.form_tests, "linear": dict(ctx.linear), "tied": tied,
        "features": sorted(ctx.features),
        "conditions_text": "; ".join(si.full_form_text(c) if hasattr(si, "full_form_text") else ff(c)
                                     for c in rubi_constraints if not (isinstance(c, list) and c[0] == "FreeQ")),
        "fractional": frac, "nint_exponents": nint_exp,
        "uses_nint": any(lit[0] == "NotIntegerQ" for cl in clauses for lit in cl),
        "uses_rat": any(lit[0] == "RationalQ" for cl in clauses for lit in cl),
        "v2": v2, "heads": heads_used, "domains": domains,
        "funcs": [f for f in funcs_used if not (shaped and f in shaped.witnesses)],
        "shapes": (shaped.notes if shaped else []) + nonzero_notes + ([earlier[1]] if earlier else []),
        "pattern_conditions": conditions_nz,
        "integer_parts": list(ctx.integer_parts.values()),
        "syntactic": st.syntactic, "integrability": st.integrability, "inlined": st.inlined, "expansions": sorted(ctx.expansions), "shared": shared,
    }


def subterms(e):
    """e and the terms inside it."""
    yield e
    for z in children(e) + ([e[2]] if e[0] == "app1" else [e[2], e[3]] if e[0] == "app2"
                            else [e[1], e[2]] if e[0] == "pow" else []):
        yield from subterms(z)


def fn_at(e, x: str, known=()) -> bool:
    """Whether e applies a function metavariable (other than the `known` ones) to a term with x
    free in it."""
    if e[0] == "fn" and x in expr_vars(e) and e[1] not in known:
        return True
    if e[0] == "bind":
        return any(fn_at(z, x, known) for z in e[4]) or (
            e[2] != x and any(fn_at(z, x, known) for z in e[3]))
    return any(fn_at(z, x, known) for z in children(e) + (
        [e[2]] if e[0] == "app1" else [e[2], e[3]] if e[0] == "app2"
        else [e[1], e[2]] if e[0] == "pow" else []))


def check_rational(conds: list, terms: list) -> None:
    """Numerator[u] and Denominator[u] have a meaning only where u is rational, so a rule whose
    result names one must have conditions that make u rational; otherwise its result would be
    undefined on instances RUBI applies it to."""
    fraction = ("rubi1#Denominator", "rubi1#Numerator")
    exact, single = [], set()
    for c in conds:
        if c[0] in ("rat", "int"):
            exact.append(c[1])
        if c[0] != "or":  # a condition on Denominator[u] holds only where that is defined
            exact += [t[2][0] for e in cond_exprs(c) for t in subterms(e)
                      if t[0] == "head" and t[1] in fraction]

    def invertible(e, v) -> bool:
        """e, with rational constants, determines v rationally (v occurs once)."""
        if e == ("var", v):
            return True
        if e[0] == "app2" and e[1] in ("add", "mul"):
            for a, b in ((e[2], e[3]), (e[3], e[2])):
                if v in expr_vars(a) and v not in expr_vars(b):
                    k = closed_value(b)
                    return (k is not None and (e[1] == "add" or k != 0)
                            or e[1] == "add" and rational(b)) and invertible(a, v)
        return e[0] == "pow" and closed_value(e[2]) == -1 and invertible(e[1], v)

    def rational(e) -> bool:
        if e in exact or closed_value(e) is not None:
            return True
        if e[0] == "var":
            return e[1] in single
        if e[0] == "app2" and e[1] in ("add", "mul"):
            return rational(e[2]) and rational(e[3])
        return e[0] == "pow" and closed_value(e[2]) == -1 and rational(e[1])

    grown = True
    while grown:
        known = [e for e in exact] + [
            _add(a, _mul(("int", -1), b)) for c in conds if c[0] == "eq" for a, b in [c[1:]]
            if not ({v for v in expr_vars(a)} & {v for v in expr_vars(b)})]
        new = {v for e in known for v in expr_vars(e) if v not in single and invertible(e, v)}
        grown = bool(new)
        single |= new
    for e in terms:
        for t in subterms(e):
            if t[0] == "head" and t[1] in fraction and not rational(t[2][0]):
                name = t[1].split("#")[1]
                raise Unsupported(name, f"the result has {name}[u], which OSR reads on rational "
                                  "values only, and no condition makes u rational")


def _uses_fn(e, f: str) -> bool:
    if e[0] == "fn" and e[1] == f:
        return True
    subs = children(e) + ([e[2]] if e[0] == "app1" else [e[2], e[3]] if e[0] == "app2"
                          else [e[1], e[2]] if e[0] == "pow" else [])
    return any(_uses_fn(z, f) for z in subs)


def ff(t) -> str:
    """FullForm text of a parsed term (as in data/*.tsv)."""
    if isinstance(t, list):
        head, *args = t
        inner = ", ".join(ff(a) for a in args)
        return "{" + inner + "}" if head == "List" else f"{ff(head)}[{inner}]"
    return str(t)


# ------------------------------------------------------------------- Lean

def lean_str(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def lean_expr(e) -> str:
    k = e[0]
    if k == "var":
        return f"(.var {lean_str(e[1])})"
    if k == "int":
        return f"(.int {e[1]})" if e[1] >= 0 else f"(.int ({e[1]}))"
    if k == "pi":
        return "(.const .pi)"
    if k == "app1":
        return f"(.app1 .{e[1]} {lean_expr(e[2])})"
    if k == "app2":
        return f"(.app2 .{e[1]} {lean_expr(e[2])} {lean_expr(e[3])})"
    if k == "pow":
        return f"(.pow {lean_expr(e[1])} {lean_expr(e[2])})"
    if k == "head":
        return f"(.head {omsym(e[1])} {lean_args(e[2])})"
    if k == "fn":
        return f"(.fn {lean_str(e[1])} {lean_args(e[2])})"
    if k == "bind":
        return f"(.bind {omsym(e[1])} {lean_str(e[2])} {lean_args(e[3])} {lean_args(e[4])})"
    raise AssertionError(e)


def lean_args(xs) -> str:
    return "(.args [" + ", ".join(lean_expr(a) for a in xs) + "])"


def lean_cond(c) -> str:
    k = c[0]
    if k == "or":
        return f".or ({lean_cond(c[1])}) ({lean_cond(c[2])})"
    if k in ("int", "nint", "rat", "nrat", "defined"):
        return f".{k} {lean_expr(c[1])}"
    if k == "pred":
        return f".pred {omsym(c[1])} {lean_str(c[2])} {lean_args(c[3])} {lean_args(c[4])}"
    return f".{k} {lean_expr(c[1])} {lean_expr(c[2])}"


def and_list(xs: list[str]) -> str:
    xs = list(xs)
    if len(xs) <= 1:
        return "".join(xs)
    if len(xs) == 2:
        return f"{xs[0]} and {xs[1]}"
    return ", ".join(xs[:-1]) + ", and " + xs[-1]


# The texts of OSR/IntegrationFindings.lean.
COND_FINDING = ("conditions: RUBI's {} become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.")
REC_FINDING = ('residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.')

HEURISTIC_FINDING = (
    "heuristic: RUBI's {tests} only steer its choice between rules by the form of terms and have no "
    "fixed mathematical meaning; they are not stated (read as satisfied). A counterexample refutes the "
    "rule as RUBI applies it only if it also passes {them}.")


STATED2_NOTE = (" with its second batch of semantics (LinearQ, D and Coefficient of a linear "
                "term, form tests, user options)")


V2_NOTE = " with core v2 constructs (docs/core-v2.md)"


def tied_findings(rule: dict) -> list[str]:
    return [f"identity: RUBI's {ff(c)} compares {v} with {ff(e)} as functions of x (Mathematica's "
            f"PossibleZeroQ of the difference), so {v} is stated as {ff(e)}."
            for v, e, c in rule.get("tied", ())]


def findings(rule: dict) -> list[str]:
    out = ["stated: transcribed mechanically by " + GENERATOR
           + (V2_NOTE if rule.get("v2") else STATED2_NOTE if rule["features"] else "")
           + " from the vendored rule list."]
    out += findings_v2(rule) if rule.get("v2") else rule["shapes"]
    if rule["integrals"]:
        out.append(REC_FINDING)
    if rule["conditions_text"]:
        out.append(COND_FINDING.format(rule["conditions_text"]))
    if rule["numeric_independent"]:
        vs = rule["numeric_independent"]
        out.append(
            f"independence: {', '.join(vs)} {'is' if len(vs) == 1 else 'are'} not in the v0.1 FreeQ list, "
            f"but RUBI's numeric conditions on {'it' if len(vs) == 1 else 'them'} only hold for numbers, "
            f"so the v1 rule declares {'it' if len(vs) == 1 else 'them'} independent of x.")
    if rule["eq_independent"]:
        vs = rule["eq_independent"]
        out.append(
            f"independence: {', '.join(vs)} {'is' if len(vs) == 1 else 'are'} not in the v0.1 FreeQ list and "
            f"no condition constrains {'it' if len(vs) == 1 else 'them'}; the v1 rule declares "
            f"{'it' if len(vs) == 1 else 'them'} independent of x, so it states only the instances where "
            f"{'it does' if len(vs) == 1 else 'they do'} not depend on x.")
    if rule["unbound"]:
        vs = rule["unbound"]
        out.append(
            f"independence: RUBI's FreeQ list also names {and_list(vs)}, which neither the pattern nor the "
            f"rest of the rule uses; the statement leaves {'it' if len(vs) == 1 else 'them'} out.")
    if rule["heuristics"]:
        tests = [ff(h) for h in rule["heuristics"]]
        out.append(HEURISTIC_FINDING.format(tests=and_list(tests),
                                            them="it" if len(tests) == 1 else "them"))
    for v, cs in sorted(rule["linear"].items()):
        kept = ("ne", ("var", cs[-1]), ("int", 0)) in rule["conditions"]  # not if a range row replaces them
        if len(cs) == 2:
            v0, v1 = cs
            out.append(
                f"linear: RUBI's LinearQ[{v}, x] holds when {v} is a polynomial of degree 1 in x "
                f"(PolyQ[{v}, x, 1]: degree 1 and NeQ[Coefficient[{v}, x, 1], 0]). Every such {v} has "
                f"the value {v0} + {v1} x with {v0} and {v1} free of x, so {v} is stated as {v0} + {v1} x "
                f"with {v0} and {v1} independent of x" + (f" and the condition {v1} ≠ 0 (relation1#neq, read on "
                "values as NeQ is)" if kept else "") + f"; Coefficient[{v}, x, k] is read as {v0}, {v1} or 0 for k = 0, 1 or "
                f"more.")
        else:
            v0, v1, v2 = cs
            out.append(
                f"quadratic: RUBI's QuadraticQ[{v}, x] holds when {v} is a polynomial of degree 2 in x "
                f"(PolyQ[{v}, x, 2]) that is not a monomial c x^2 (Coefficient[{v}, x, 0] and "
                f"Coefficient[{v}, x, 1] not both the literal 0). Every such {v} has the value "
                f"{v0} + {v1} x + {v2} x^2 with {v0}, {v1} and {v2} free of x, so {v} is stated so, with "
                f"{v0}, {v1} and {v2} independent of x" + (f" and the conditions {v2} ≠ 0 and ({v0} ≠ 0 or "
                f"{v1} ≠ 0), read on values as NeQ is" if kept else "") + f"; Coefficient[{v}, x, k] is read as {v0}, {v1}, "
                f"{v2} or 0 for k = 0, 1, 2 or more.")
    out += tied_findings(rule)
    if "identity" in rule["features"]:
        out.append("identity: RUBI's EqQ and NeQ between terms that depend on x compare them as "
                   "functions of x (Mathematica's PossibleZeroQ of the difference); both are "
                   "polynomials in x here, so they are compared coefficient by coefficient, each "
                   "comparison read on values (EqQ: every coefficient equal; NeQ: some coefficient "
                   "different).")
    if "D" in rule["features"]:
        out.append("derivative: RUBI's D[u, x] of a polynomial u in x is read as its derivative, "
                   "computed by the sum, product and power rules.")
    if rule["form_tests"]:
        tests = [ff(h) for h in rule["form_tests"]]
        out.append(
            f"form tests: RUBI's {and_list(tests)} only {'tests' if len(tests) == 1 else 'test'} "
            "whether a term is already written in the normal form the rule rewrites it into, "
            "which leaves its value unchanged; read as satisfied, the statement covers the "
            "instances in either form.")
    if rule["options"]:
        tests = [ff(h) for h in rule["options"]]
        out.append(
            f"option: RUBI's {and_list(tests)} {'tests a user setting' if len(tests) == 1 else 'test user settings'} "
            "($UseGamma, False by default) that chooses between equivalent forms of the result and has "
            "no mathematical meaning; read as satisfied (under Not too), the statement covers the "
            "instances RUBI applies the rule to under either setting.")
    if rule["signs"]:
        out.append("signs: RUBI's PosQ[u] and NegQ[u] are read on the values of the metavariables, as "
                   "u > 0 and u < 0 (relation1#gt); RUBI also applies them to symbolic terms by their form, "
                   "which the v1 conditions do not reproduce.")
    if rule["helpers"]:
        out.append(f"helpers: RUBI's {and_list(rule['helpers'])} are read as the value they compute "
                   "(Dist[u, v] and ExpandIntegrand[u, v, x] as u v, Unintegrable[u, x] as the residual "
                   "integral of u, the others as their first argument).")
    if rule["with"]:
        out.append("local constants: the constants of RUBI's With are substituted into the result.")
    if rule["roots"]:
        out.append("roots: RUBI's Rt[u, n] is read as the principal root, root(u, 2) for n = 2 and u^(1/n) "
                   "otherwise; RUBI chooses among the n-th roots by the form of u.")
    if rule["fractional"] or rule["nint_exponents"]:
        why = []
        if rule["fractional"]:
            why.append("the integrand has the non-integer exponent" + ("s " if len(rule["fractional"]) > 1 else " ")
                       + and_list(rule["fractional"]))
        if rule["nint_exponents"]:
            why.append("the conditions require the exponent" + ("s " if len(rule["nint_exponents"]) > 1 else " ")
                       + and_list(rule["nint_exponents"]) + " not to be an integer")
        out.append("non-integer powers: " + " and ".join(why) + "; v1 interprets arith1#power at integer "
                   "exponents only, so the integrand is never defined under v1 and a v1 proof would be "
                   "vacuous. Prove the rule under fractional_powers/1.")
    if rule["optional"]:
        vs = [v + "." for v in rule["optional"]]
        out.append(f"matching: the optional wildcard{'s' if len(vs) > 1 else ''} "
                   f"{and_list(vs).replace(', and ', ' and ')} of the v0.1 pattern "
                   f"{'are ordinary metavariables' if len(vs) > 1 else 'is an ordinary metavariable'}; "
                   "the v1 rule does not match the instances with RUBI's default "
                   f"value{'s' if len(vs) > 1 else ''}.")
    return out


def findings_v2(rule: dict) -> list[str]:
    out = []
    heads = rule["heads"]
    stmt = ("v2: the rule uses core v2 constructs; it is stated by CRule.HoldsX (and CRule.HoldsFX "
            "under fractional_powers/1) with the head list `<rule>.heads`")
    stmt += (" (" + and_list(heads) + ")" if heads else
             " (empty: a condition says only that a term has a value)" if "'defined'" in str(rule["conditions"]) else
             " (empty: only function metavariables)" if rule["funcs"] or not rule.get("excluded") else
             " (empty: the rule only leaves out points)")
    if rule["domains"] != ["real", "complex"]:
        stmt += f", over {and_list(['ℝ' if d == 'real' else 'ℂ' for d in rule['domains']])} only: " \
                "a head it uses has no meaning in the other domain"
    out.append(stmt + ". CRule.Holds and CRule.HoldsF do not apply to it.")
    if rule["funcs"]:
        fs = rule["funcs"]
        out.append(
            f"function metavariables: RUBI's {and_list(fs)} may depend on x; "
            f"{'it is' if len(fs) == 1 else 'they are'} stated as function metavariables "
            f"(Expr.fn) applied to {'its' if len(fs) == 1 else 'their'} arguments, so the "
            "statement covers every function, with every domain.")
    out += rule["shapes"]
    for name, arg in rule["integer_parts"]:
        out.append(
            f"integer parts: RUBI's IntPart[u] and FracPart[u] = u - IntPart[u] (of {expr_text(arg)}) "
            "depend on how u is written (IntPart is 0 for a symbol); they are stated as "
            f"{name}(u) and u - {name}(u) with the condition that {name}(u) is an integer, "
            f"{name} being a function metavariable. So the statement holds for every integer in "
            "place of IntPart[u], RUBI's choice included. A counterexample refutes the rule as "
            "RUBI applies it only if its integer is RUBI's.")
    if any(c[0] == "pred" and c[1] == "osr1#identity" for c in rule["conditions"]):
        out.append(
            "identity: RUBI's EqQ between terms that depend on x compares them as functions of x; "
            "it is stated as osr1#identity (both sides defined at every x, and equal).")
    if any(c[0] == "pred" and c[1] == "osr1#agree" for c in rule["conditions"]):
        out.append(
            "agreement: RUBI's EqQ between terms that depend on x compares them as terms; it is stated as "
            "osr1#agree (the two are equal wherever both are defined). At least as general as RUBI's test.")
    out += tied_findings(rule)
    if rule.get("real_empty"):
        out.append(
            "conditions: over ℝ the rule has no instance (data/no-instance.tsv), so a proof there "
            f"would be vacuous. {rule['real_empty']}")
    if rule["syntactic"]:
        tests = [ff(h) for h in rule["syntactic"]]
        out.append(
            f"syntactic: RUBI's {and_list(tests)} only {'tests' if len(tests) == 1 else 'test'} how "
            "terms are written, to steer RUBI between rules, and "
            f"{'implies' if len(tests) == 1 else 'imply'} nothing about values; read as satisfied "
            "(a stronger statement). A counterexample refutes the rule as RUBI applies it only if it "
            f"also passes {'it' if len(tests) == 1 else 'them'}.")
    if rule["integrability"]:
        tests = [ff(h) for h in rule["integrability"]]
        out.append(
            f"integrability: RUBI's {and_list(tests)} only "
            f"{'asks' if len(tests) == 1 else 'ask'} whether the residual integrals avoid "
            "hypergeometric (or Appell) functions, to keep RUBI's recursion elementary; "
            f"{'it implies' if len(tests) == 1 else 'they imply'} nothing about the identity and "
            f"{'is' if len(tests) == 1 else 'are'} read as satisfied (a stronger statement). A "
            "counterexample refutes the rule as RUBI applies it only if it also passes "
            f"{'it' if len(tests) == 1 else 'them'}.")
    if rule["inlined"]:
        tests = [ff(h) for h in rule["inlined"]]
        out.append(
            f"inlined: RUBI's {and_list(tests)} {'is' if len(tests) == 1 else 'are'} stated by "
            "RUBI's own definition (PolyQ[u, x, n] := PolyQ[u, x] && EqQ[Exponent[u, x], n] && "
            "NeQ[Coefficient[u, x, n], 0], data/vendor/rubi/IntegrationUtilityFunctions.m), the "
            "comparisons read on values.")
    if rule["expansions"]:
        out.append(
            f"expansion: RUBI's {and_list(rule['expansions'])} rewrite a term into an equal one "
            "(an expansion, not an integration step); read as the value of the term "
            "(u, or u v for two terms). Certifying the expansion is not part of this rule.")
    if rule["shared"]:
        out.append(
            "sharing: a residual integral bound by RUBI's With (IntHide or Int) is used again inside "
            "a later residual integrand; the rule has the shape antiderivShared.")
    if any(c[0] == "nrat" for c in rule["conditions"]):
        out.append("irrationality: RUBI's Not[RationalQ[u]] is read on values (Cond.nrat: u is "
                   "defined and not a rational number), as Not[IntegerQ] is.")
    return out


def expr_text(e) -> str:
    """A short text of a term, for findings."""
    if e[0] in ("var", "int"):
        return str(e[1])
    if e[0] == "app2" and e[1] in ("add", "mul"):
        return f"({expr_text(e[2])} {'+' if e[1] == 'add' else '*'} {expr_text(e[3])})"
    if e[0] == "pow":
        return f"{expr_text(e[1])}^{expr_text(e[2])}"
    return "a term"


def section_digits(path: str) -> str:
    return si.split_section(path)[0].replace(".", "_")


def module_suffix(path: str) -> str:
    title = si.split_section(path)[1]
    word = re.match(r"[A-Za-z]+", title)
    return (word.group(0).lower()[:4]) if word else "old"


# --------------------------------------------------------------- planning

class Row:
    def __init__(self, data: dict, idx: int, row: dict):
        secs = data["sections"]
        self.idx = idx
        self.home = (row.get("k", "r"), secs[row["s"]]["path"], row["n"])
        self.alts = [(k, secs[s]["path"], n) for k, s, n in row.get("a", [])]
        self.status = (row["R"], row["C"])
        self.recs = [r["id"] for r in row.get("recs", [])]
        locs = [self.home] + self.alts
        named = [l for l in locs if l[0] in ("o", "l")]
        self.name_loc = named[0] if named else self.home
        self.home_old = bool(secs[row["s"]].get("old"))


def plan_names(rows: list[Row], dup_numbers: set[str], taken_ids: set[str], layout: list[list[str]]):
    stated, decls = {c[0] for c in layout}, {c[4] for c in layout}
    for r in rows:
        kind, path, n = r.name_loc
        digits = section_digits(path)
        if kind == "r":
            r.id = f"integration.release4173_{digits}_r{n}"
            r.legacy = f"rubi@{RELEASE}:{path}.m:{n}"
            r.description = f"Rubi 4.17.3.0 {si.split_section(path)[0]} #{n}"
        else:
            r.id = f"integration.rubi_{digits}_r{n}"
            r.legacy = f"rubi:{path}:{n}"
            r.description = f"RUBI {si.split_section(path)[0]} #{n}"
        if r.id in taken_ids:
            # another section (of the other numbering) has the same number
            r.id = r.id.replace(f"_{digits}_r", f"_{digits}_{module_suffix(path)}_r")
        if r.id in taken_ids:
            raise SystemExit(f"duplicate id {r.id} for {path}:{n}")
        taken_ids.add(r.id)
        r.locator = f"{path}.m#{n}"
        hkind, hpath, hn = r.home
        r.section = si.split_section(hpath)[0]
        r.ns = "S" + section_digits(hpath) + ("List" if r.home_old and r.section in dup_numbers else "")
        r.module = f"OSR.Rubi.C{r.section.split('.')[0]}.{r.ns}"
        r.decl = ("rule" if hkind == "r" else "listRule") + str(hn)
        if r.id not in stated and f"OSR.Rubi.{r.ns}.{r.decl}" in decls:
            raise SystemExit(f"{r.id}: OSR.Rubi.{r.ns}.{r.decl} is already in {LAYOUT.name}")


def load_tsv_index(tsv: pathlib.Path) -> dict:
    out = {}
    with tsv.open(encoding="utf-8") as f:
        header = f.readline().rstrip("\n").split("\t")
        col = {name: i for i, name in enumerate(header)}
        for line in f:
            c = line.rstrip("\n").split("\t")
            out[(c[col["section"]], int(c[col["rule"]]))] = (
                c[col["rubi_version"]], c[col["pattern"]], c[col["conditions"]], c[col["result"]])
    return out


def build_rows(export, report, rules, release_rules, extensions):
    data = si.build(export, report, rules, release_rules, {}, "", extensions)
    return data, [Row(data, i, r) for i, r in enumerate(data["rows"])]


def load_layout() -> list[list[str]]:
    lines = [l for l in LAYOUT.read_text(encoding="utf-8").splitlines() if l and not l.startswith("#")]
    return [l.split("\t") for l in lines[1:]]


def plan(export_dir: pathlib.Path):
    export = json.loads((export_dir / "integration.osr.json").read_text(encoding="utf-8"))
    report = json.loads((export_dir / "integration.report.json").read_text(encoding="utf-8"))
    rules = si.load_rules(ROOT / "data" / "rubi-rules.tsv")
    release_rules = si.load_rules(ROOT / "data" / "rubi-release-rules.tsv")
    extensions = si.load_extensions(export_dir)
    # Paths whose section number is used by two paths of the lists.
    nums = collections.defaultdict(set)
    for path, *_ in rules + release_rules:
        nums[si.split_section(path)[0]].add(path)
    dup_numbers = {n for n, ps in nums.items() if len(ps) > 1}
    data, rows = build_rows(export, report, rules, release_rules, extensions)
    own = re.compile(r"^(unsupported|not applicable) \(" + re.escape(GENERATOR))
    targets = [r for r, d in zip(rows, data["rows"]) if not r.recs and (
        all(x in ("ns", "nm") for x in r.status)
        or (r.status in (("x", "x"), ("na", "na")) and own.match(d.get("why", ""))))]
    layout = load_layout()
    plan_names(targets, dup_numbers, {r["id"] for r in export["rules"]}, layout)
    # Stated since the export was written: the layout has the rule.
    stated = {c[0] for c in layout}
    return [r for r in targets if r.id not in stated], layout


# ---------------------------------------------------------------- output

STATED_HEADER = """module

@[expose] public section

/-! # RUBI {title}: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.{ns}

end OSR.Rubi.{ns}
"""

PROOFS_HEADER = """module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import {stated}
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section {section}: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.{ns}

end OSR.Rubi.{ns}
"""
UNIT = 25  # rules per proofs module, the unit of work

NOT_MIGRATED_HEADER = ("# Rubi rules with no OSR statement, and why (read by scripts/Export.lean and "
                       "scripts/state_rubi_rules.py).\nlegacy_id\treason\n")


def rule_imports(d: dict) -> list[str]:
    if not d.get("v2"):
        return ["OSR.Rubi.Stated.Common"]
    return ["OSR.HeadSemantics", "OSR.Rubi.Stated.Common"] + sorted({HEADS[h][1] for h in d["heads"]})


def render_rule(r: Row, d: dict) -> str:
    lines = [f"/-- {r.description} -/",
             f"def {r.decl} : CRule where",
             f"  id := {lean_str(r.id)}; legacyId := some {lean_str(r.legacy)}",
             f"  shape := .{d['shape']}; x := {lean_str(d['x'])}",
             f"  body := {lean_expr(d['body'])}",
             f"  result := {lean_expr(d['result'])}"]
    if d["integrals"]:
        ints = ",\n    ".join(f"({lean_str(h)}, {lean_expr(H)})" for h, H in d["integrals"])
        lines.append(f"  integrals := [{ints}]")
    if d["substs"]:
        sb = ",\n    ".join(f"({lean_str(h)}, {lean_expr(g)})" for h, g in d["substs"])
        lines.append(f"  substs := [{sb}]")
    if d["independent"]:
        lines.append(f"  independent := [{', '.join(lean_str(v) for v in d['independent'])}]")
    if d["conditions"]:
        cs = ",\n    ".join(lean_cond(c) for c in d["conditions"])
        lines.append(f"  conditions := [{cs}]")
    if d.get("excluded"):
        lines.append(f"  excluded := [{', '.join(lean_expr(e) for e in d['excluded'])}]")
    for key, field in (("off_cut_real", "offCutReal"), ("off_cut_complex", "offCutComplex")):
        if d.get(key):
            lines.append(f"  {field} := [{', '.join(lean_expr(e) for e in d[key])}]")
    lines.append(f"  priority := {PRIORITY_BASE + r.idx}")
    lines.append(f"  description := {lean_str(r.description)}")
    if r.name_loc[0] == "r":
        lines.append(f"  provenance := release {lean_str(r.locator)}")
    elif r.name_loc[0] == "l":
        lines.append(f"  provenance := migratedList {lean_str(r.legacy)} {lean_str(r.locator)}")
    else:
        lines.append(f"  provenance := migrated {lean_str(r.legacy)} {lean_str(r.locator)}")
    if d.get("v2"):
        hs = ", ".join(HEADS[h][0] for h in d["heads"])
        lines += ["", f"/-- The heads `{r.decl}` uses, with their registered meanings. -/",
                  f"noncomputable def {r.decl}.heads : List OSR.HeadSem := [{hs}]"]
    return "\n".join(lines) + "\n"


def stated_text(title: str, ns: str, items: list) -> str:
    """A new stated module."""
    text = STATED_HEADER.format(ns=ns, title=title)
    imports = "".join(f"public import {m}\n" for m in sorted({m for _, d in items for m in rule_imports(d)}))
    text = text.replace("module\n\n", f"module\n\n{imports}\n", 1)
    end = f"\nend OSR.Rubi.{ns}\n"
    body = "\n".join(render_rule(r, d) for r, d in items)
    return (text[:-len(end)] + "\nsection\n\nopen OSR OSR.Calculus OSR.Rubi.Stated.Common\n\n"
            + body + "\nend\n" + end)


def new_units(module: str, rows: list[list[str]], n: int) -> list[str]:
    """Names of new proofs modules for n rules, after the section's existing ones (which other
    work is using, and which new rules must not make Lean rebuild)."""
    have = {c[3].rsplit(".", 1)[1] for c in rows if c[3].startswith(module + ".")}
    count = -(-n // UNIT)
    if not have and count == 1:
        return [f"{module}.Proofs"]
    top = max((int(m.group(1) or 1) for u in have if (m := re.match(r"Proofs(\d*)", u))), default=0)
    return [f"{module}.Proofs{top + 1 + i}" for i in range(count)]


def layout_row(r: Row, stated: str, proofs: str) -> list[str]:
    decl = f"OSR.Rubi.{r.ns}.{r.decl}"
    names = [f"{decl}_{k}{c}{dom}" for c in ("", "counterexample_") for k in STATEMENTS
             for dom in ("real", "complex")]
    return [r.id, r.section, stated, proofs, decl, " ".join(names)]


def translate_shapes(src, reason: Unsupported, earlier: tuple | None = None) -> dict:
    """The rule with Rubi's structural tests read as properties, or `reason` if it has none."""
    try:
        return translate(*src, v2=True, shapes=True, earlier=earlier)
    except Unsupported as u:
        raise (u if reason.what in rubi_shapes.READ else reason) from None


def translate_readings(src, legacy: str, reason: Unsupported, earlier: tuple | None = None,
                       tests: bool = True) -> dict:
    """The rule with the readings of scripts/rubi_readings.py, or the reason why it has none."""
    if reason.what in PROGRAMS or reason.what in SPECIAL_FUNCTIONS - {"Binomial", "Factorial"}:
        raise reason
    d = translate(*src, v2=True, shapes=True, earlier=earlier, readings=legacy, tests=tests)
    d["conditions"] = without_repeats(d["conditions"])
    return d


def translate_rule(src, legacy: str, rule: str | None = None, tests: bool = True) -> dict:
    """The rule (pattern, conditions, result) as rule data, with the first readings that state it.
    With `rule`, its id, the tests that data/condition-ranges.tsv names are left out or replaced.
    Without `tests`, the condition that an earlier rule leaves to this one is left out too."""
    if rule in RANGES:
        return ranged_rule(src, legacy, rule)
    earlier = case_condition(legacy) if tests else None
    try:
        if rubi_readings.key(legacy) in rubi_readings.ANY_ROOT:
            d = translate_readings(src, legacy, Unsupported("Rt"), earlier, tests)
        else:
            d = translate(*src, earlier=earlier)
            if not {legacy} & (EXCLUDED_POINTS.keys() | BRANCH_CUTS.keys() | UNKNOWN_FACTORS):
                return d
            d = translate(*src, v2=True)  # only the core v2 statements leave points out
    except Unsupported:
        try:
            d = translate(*src, v2=True, earlier=earlier)
        except Unsupported as v2:
            try:
                d = translate_shapes(src, v2, earlier)
            except Unsupported as left:
                d = translate_readings(src, legacy, left, earlier, tests)
    rat = [c[1] for c in d["conditions"] if c[0] == "rat"]
    if any(c[0] == "nrat" and c[1] in rat for c in d["conditions"]):
        # 9.1 #7: Not[RationalQ[p]] and RationalQ[Simplify[p]]
        d = translate_readings(src, legacy, Unsupported("RationalQ"), earlier, tests)
    if any(c[0] == "nrat" and ("rat", c[1]) in d["conditions"] for c in d["conditions"]):
        raise Unsupported("RationalQ", "the conditions tell a term from its simplified "
                          "form; read on values they contradict each other")
    if legacy in EXCLUDED_POINTS:
        exclude_points(d, *EXCLUDED_POINTS[legacy])
    if legacy in BRANCH_CUTS:
        leave_out_cuts(d, *BRANCH_CUTS[legacy])
    return d


def without_conditions(e):
    """An expression of RUBI without the tests inside it: `e /; test` is `e`."""
    if not isinstance(e, (list, tuple)):
        return e
    if e and e[0] == "Condition":
        return without_conditions(e[1])
    return type(e)(without_conditions(a) for a in e)


def pred_heads(cs):
    """The predicate heads of conditions, also inside `or`."""
    for c in cs:
        if c[0] == "or":
            yield from pred_heads(c[1:])
        elif c[0] == "pred":
            yield c[1]


NUMBER_TEST = re.compile(r"(EqQ|NeQ|GtQ|LtQ|GeQ|LeQ|IGtQ|ILtQ|IntegerQ|RationalQ)\[|Not\[(IntegerQ|RationalQ)\[")


def two_sides(t: list) -> list:
    """The sides of a comparison of condition-ranges.tsv.  LeQ[a, n, b] would lose b, so it is an error."""
    if len(t) != 3:
        raise ValueError(f"{RANGES_PATH.name}: {t[0]} with {len(t) - 1} arguments; a comparison has two: "
                         "write LeQ[a, n, b] as LeQ[a, n]; LeQ[n, b]")
    return t[1:]


def ranged_rule(src, legacy: str, rule: str) -> dict:
    """The rule with the conditions of its rows in data/condition-ranges.tsv."""
    pattern, conditions, result = src
    added, marked, whole_pattern, dropped, shapes = [], [], False, set(), []
    for test, stated, *_ in RANGES[rule]:
        new = [] if stated == "-" else stated.split("; ")
        if test == "*":
            continue
        if test in ("added", "follows"):
            marked.append((test, stated))
            continue
        if test in ("+", "pattern", "all"):
            added += new
            whole_pattern |= test != "+"
            if test == "all":
                free = [c for c in si.parse_full_form(conditions)[1:] if c[0] == "FreeQ"]
                # A parameter that RUBI only tests as a number is free of x too.
                bound = set(re.findall(r"\b([A-Za-z]\w*)[._]", pattern)) - {"x"}
                # LinearQ[u, x] and QuadraticQ[u, x] also say what u is: a polynomial with these coefficients.
                shapes = [c for c in si.parse_full_form(conditions)[1:] if c[0] in POLY_TESTS]
                bound -= {n for c in shapes for n in re.findall(r"\b[A-Za-z]\w*\b", ff(c))}
                tested = {n for c in si.parse_full_form(conditions)[1:]
                          if c[0] != "FreeQ" and not (c[0] == "Not" and c[1][0] == "FreeQ")
                          for n in re.findall(r"\b[A-Za-z]\w*\b", ff(c))}
                known = {n for c in free for n in re.findall(r"\b[A-Za-z]\w*\b", ff(c))}
                # InverseFunctionFreeQ[u, x] and Not[MatchQ[u, form]] are tests of a function u of x.
                known |= {n for c in si.parse_full_form(conditions)[1:]
                          for c in [c[1] if c[0] == "Not" and c[1][0] == "MatchQ" else c]
                          if c[0] in ("InverseFunctionFreeQ", "MatchQ")
                          for n in re.findall(r"\b[A-Za-z]\w*\b", ff(c[1]))}
                # EqQ[u^2 - (1 - 2 I/(I + c x))^2, 0] compares a function u of x with a term in x.
                in_x, others = set(), set()
                for c in si.parse_full_form(conditions)[1:]:
                    names = set(re.findall(r"\b[A-Za-z]\w*\b", ff(c)))
                    if c[0] == "EqQ" and "x" in names:
                        in_x |= names
                    elif c[0] != "FreeQ":
                        others |= names
                known |= in_x - others
                if numbers := sorted(bound & tested - known):
                    free.append(["FreeQ", ["List", *numbers], "x"])
                conditions = ff(["List", *free, *shapes])
                result = ff(without_conditions(si.parse_full_form(result)))
        elif test in conditions or test in result:
            new = new[0] if len(new) == 1 else f"And[{', '.join(new)}]" if new else "True"
            conditions, result = (t.replace(test, new) for t in (conditions, result))
            dropped |= set(re.findall(r"\b[a-z]\b", test)) if NUMBER_TEST.match(test) else set()
        else:
            raise ValueError(f"{RANGES_PATH.name}: {rule} has no test {test}")
    # A parameter that only a dropped test names as a number is free of x.
    dropped &= set(re.findall(r"\b([A-Za-z]\w*)[._]", pattern)) - {"x"}
    if dropped := sorted(dropped - set(re.findall(r"\b[A-Za-z]\w*\b", conditions))):
        conditions = conditions[:-1] + f", FreeQ[{{{', '.join(dropped)}}}, x]}}"
    d = translate_rule((pattern, conditions, result), legacy, tests=not any(r[0] == "all" for r in RANGES[rule]))
    ctx = Ctx("x")
    ctx.v2, ctx.funcs = True, function_names(d["body"])

    def literal(t):
        if t[0] == "Or":
            return functools.reduce(lambda p, q: ("or", p, q), map(literal, t[1:]))
        if t[0] == "IntegerQ":
            return ("int", conv(t[1], ctx, False))
        if t[0] == "RationalQ":
            return ("rat", conv(t[1], ctx, False))
        if t[0] == "Not" and t[1][0] == "IntegerQ":
            return ("nint", conv(t[1][1], ctx, False))
        if t[0] == "Defined":
            return ("defined", conv(t[1], ctx, False))
        if t[0] in ("DefinedNearQ", "OpenDomainQ", "NonconstantQ", "ApartQ"):
            return ("pred", rubi_readings.PREDICATES[t[0]], ctx.x, [conv(u, ctx, False) for u in t[1:]], [])
        a, b = (conv(u, ctx, False) for u in two_sides(t))
        if t[0] == "AboveQ":  # a > b for terms that contain x
            return ("pred", rubi_readings.PREDICATES["AboveQ"], ctx.x, (a, b), ())
        return {"NeQ": ("ne", a, b), "EqQ": ("eq", a, b), "GtQ": ("gt", a, b), "GeQ": ("ge", a, b),
                "LtQ": ("gt", b, a), "LeQ": ("ge", b, a)}[t[0]]
    if shapes:  # only for the coefficients
        d["conditions"] = []
    elif whole_pattern:
        left_out = [literal(t) for t in d["pattern_conditions"]]
        d["conditions"] = [c for c in d["conditions"] if c not in left_out]
    d["ranged"] = [literal(si.parse_full_form(t)) for t in added]
    d["marked"] = {(kind, t): literal(si.parse_full_form(t)) for kind, t in marked}
    d["conditions"] = d["conditions"] + d["ranged"]
    used = set(d["heads"]) | set(pred_heads(d["ranged"]))
    d["heads"] = sorted(used, key=list(HEADS).index)
    if "'defined'" in str(d["ranged"]) and not d["v2"]:  # Cond.defined is a core v2 construct
        d["v2"], d["heads"] = True, []
    return d


def open_math(t) -> dict:
    """A condition or term of condition-ranges.tsv as OpenMath JSON, for extra_conditions.text."""
    if not isinstance(t, list):
        s = str(t)
        return {"kind": "OMI", "integer": int(s)} if re.fullmatch(r"-?\d+", s) else {"kind": "OMV", "name": s}

    def om(name: str, *args) -> dict:
        return {"kind": "OMA", "applicant": {"kind": "OMS", "cd": "", "name": name}, "arguments": list(args)}
    h, args = t[0], [open_math(a) for a in t[1:]]
    if h == "Multiply":
        number, above, below = 1, [], []
        todo = list(t[1:])
        while todo:
            f = todo.pop(0)
            if isinstance(f, list) and f[0] == "Multiply":
                todo = f[1:] + todo
            elif isinstance(f, list) and f[0] == "Power" and str(f[2]) == "-1":
                below.append(open_math(f[1]))
            elif not isinstance(f, list) and re.fullmatch(r"-?\d+", str(f)):
                number *= int(f)
            else:
                above.append(open_math(f))
        if abs(number) != 1 or not above:
            above.insert(0, open_math(abs(number)))
        up, down = (x[0] if len(x) == 1 else om("times", *x) if x else None for x in (above, below))
        out = om("divide", up, down) if below else up
        return om("unary_minus", out) if number < 0 else out
    integers = {"kind": "OMS", "cd": "", "name": "Z"}
    if h == "Not" and t[1][0] == "IntegerQ":
        return om("notin", open_math(t[1][1]), integers)
    if h == "IntegerQ":
        return om("in", args[0], integers)
    if h == "Defined":
        return om("defined", args[0])
    if h == "D":
        return {"kind": "OMV", "name": f"{t[1]}'"}
    if args == [{"kind": "OMV", "name": "x"}]:  # a function metavariable: f(x)
        return {"kind": "OMA", "applicant": {"kind": "OMV", "name": h}, "arguments": args}
    if h in ("DefinedNearQ", "OpenDomainQ", "NonconstantQ"):
        return om(h[:-1].lower(), *args)
    return om({"NeQ": "neq", "ApartQ": "neq", "EqQ": "eq", "GtQ": "gt", "AboveQ": "gt", "GeQ": "geq", "LtQ": "lt", "LeQ": "leq", "Or": "or",
               "Add": "plus", "Multiply": "times", "Power": "power", "Rt": "root",
               "Log": "ln", "Sinh": "sinh"}[h], *args)


# What RUBI's rule does without an added condition: for all parameters that the condition excludes,
# or for some of them, if the range is only sufficient.
OUTCOMES = ("fails", "has no value", "can fail", "can have no value", "not examined")


def added_notes(stated: str, real: str, complex_: str) -> list[str]:
    """The notes of a condition that does not follow from RUBI's tests. scripts/extra_conditions.py
    reads them for the status page."""
    said = extra_conditions.text(open_math(si.parse_full_form(stated)))
    if real == complex_:
        return [f"added: {said}, RUBI's rule {real} without it"]
    return [f"added over {name}: {said}, RUBI's rule {how} without it"
            for name, how in (("ℝ", real), ("ℂ", complex_)) if how not in ("-", "not examined")]


def check_added(rule: str, rows: list, stated: list, rubi: list, marked: set) -> None:
    """Every condition of the statement follows from RUBI's tests by the steps of implied.py, or has
    a row that says why it follows ("follows"), or a row that names it as an addition ("added")."""
    def frozen(e):  # the arguments of a function metavariable are a list
        return tuple(map(frozen, e)) if isinstance(e, (tuple, list)) else e
    stated, rubi = [frozen(c) for c in stated], [frozen(c) for c in rubi]
    literals = {(test, text): frozen(c) for (test, text), c in marked.items()}
    said: dict = {}
    for test, text, real, complex_, why in rows:
        if test in ("added", "follows"):
            c = literals[test, text]
            if c not in stated:
                raise ValueError(f"{RANGES_PATH.name}: {rule} has no condition {text}")
            for domain, value in (("R", real), ("C", complex_)):
                if value == "-":
                    continue
                if value not in (OUTCOMES if test == "added" else ("yes",)) or (c, domain) in said:
                    raise ValueError(f"{RANGES_PATH.name}: {rule}: {test} {text}: {value}")
                if test == "follows" and not why:
                    raise ValueError(f"{RANGES_PATH.name}: {rule}: why does {text} follow?")
                said[c, domain] = test
    for c in stated:
        for domain in "RC":
            implied_ = implied.follows(c, rubi, domain)
            if implied_ and (c, domain) in said:
                raise ValueError(f"{RANGES_PATH.name}: {rule}: {c} follows from RUBI's tests (over {domain})")
            if not implied_ and (c, domain) not in said:
                raise ValueError(f"{RANGES_PATH.name}: {rule}: {c} does not follow from RUBI's tests (over "
                                 f"{domain}): it needs a row \"added\" or \"follows\"")


ONLY_CHOOSE = "RUBI's tests only choose between rules"


def range_notes(rows: list, rubi_tests: str, unconditional: bool = False) -> list[str]:
    """The notes of a rule for its rows in data/condition-ranges.tsv."""
    out = []
    added = [r for r in rows if r[0] == "added"]
    where = "over ℂ " if added and all(r[2] == "-" for r in added) else ""
    for test, stated, real, complex_, why in rows:
        if added:
            why = why.replace(ONLY_CHOOSE + ".", f"{ONLY_CHOOSE}, but {where}they do not imply every "
                              "condition that the formula needs.")
        if test == "added":
            out += added_notes(stated, real, complex_)
            continue
        if test == "follows":
            said = extra_conditions.text(open_math(si.parse_full_form(stated)))
            over = "" if real == complex_ else " over ℝ" if real == "yes" else " over ℂ"
            out.append(f"range: {said} follows from RUBI's tests{over}. {why}")
            continue
        said = "no condition" if stated == "-" else and_list(stated.split("; "))
        if test == "*":
            for name, value, other in (("ℝ", real, complex_), ("ℂ", complex_, real)):
                # A reason that names no domain is that of the exact one, if only one is.
                own = why if why.startswith(f"Over {name}") or not why.startswith("Over ") and (
                    value == "exact" or other != "exact") else ""
                if value == "exact" and unconditional:
                    out.append(f"range over {name}: holds for all parameters where both sides have a value. {own}")
                elif value == NO_SAMPLE:
                    out.append(f"range over {name}: sufficient; no sample outside the condition.")
                elif value == "exact" and why.startswith("Lean proves both directions"):
                    out.append(f"range over {name}: exact. {own}")
                elif value == "exact":
                    out.append(f"range over {name}: exact, by samples (scripts/check_ranges.py), not proved. {own}")
                elif value == "sufficient":
                    out.append(f"range over {name}: sufficient; not known to be necessary. {own}")
        elif test == "+":
            out.append(f"range: {said} is not one of RUBI's tests. {why}")
        elif test == "pattern":
            out.append(f"range: of the conditions that RUBI's pattern implies, the formula needs {said}. {why}")
        elif test == "all":
            rubi = (f"RUBI's tests ({rubi_tests}) and of the nonzero parameters" if rubi_tests else
                    "the nonzero parameters")
            out.append(f"range: the statement has {said} in place of {rubi} of its pattern. {why}")
        elif stated == "-":
            out.append(f"range: RUBI's test {test} is left out. {why}")
        else:
            out.append(f"range: RUBI's test {test} is replaced by {said}. {why}")
    for name, k in (("ℝ", 2), ("ℂ", 3)):
        if any(row[0] == "added" and row[k] == "not examined" for row in rows):
            out.append(f"range over {name}: not examined; RUBI's rule may hold there without the added conditions.")
    return out


def stated_rule(row: list[str]) -> tuple[pathlib.Path, str, str]:
    """The file, the text, and the conditions of a rule's statement, from its row in
    data/layout-v2.tsv."""
    name = row[4].rsplit(".", 1)[-1]
    files = [ROOT / (module.replace(".", "/") + ".lean") for module in (row[2], row[3])]
    # A variant can be stated with its proof, or in another file of the section.
    for path in files + sorted(set(files[0].parent.glob("*.lean")) - set(files)):
        text = path.read_text(encoding="utf-8")
        for form in (r" where\n(?:(?!\n\n).)*?\n  conditions := (\[.*?\])\n  \w+ :=.*?(?=\n\n)",
                     r" :=\s*\{ ?[\w.]+ with(?:(?!\n\n).)*? conditions := (.*?) ?\}(?=\n\n)"):
            if m := re.search(rf"^(?:@\[.*?\] )?def {re.escape(name)} : CRule{form}", text, re.M | re.S):
                return path, m[0], m[1]
        # A rule without conditions has no line for them.
        if (m := re.search(rf"^def {re.escape(name)} : CRule where\n(?:(?!\n\n).)*(?=\n\n)", text, re.M | re.S)) \
                and "\n  conditions := " not in m[0]:
            return path, m[0], "[]"
    raise ValueError(f"{row[0]} has no statement in a form that {RANGES_PATH.name} can change")


def legacy_id(row: list[str], text: str) -> str:
    """The legacyId in the text of a statement; `s!"{name}:2"` has the string `name` of a file of the section."""
    legacy = re.search(r'legacyId := some (?:s!)?"([^"]*)"', text)[1]
    if name := re.search(r"\{([\w.]+)\}", legacy):
        section = (ROOT / (row[2].replace(".", "/") + ".lean")).parent
        found = (re.search(rf'def {re.escape(name[1])} : String := "([^"]*)"', f.read_text(encoding="utf-8"))
                 for f in sorted(section.glob("*.lean")))
        legacy = legacy.replace(name[0], next(m[1] for m in found if m))
    return legacy


def with_heads(files: dict, path: pathlib.Path, name: str) -> None:
    """Give a rule its (empty) list of heads: Cond.defined is a core v2 construct, so the rule is
    proved by CRule.HoldsFX."""
    whole = files.get(path) or path.read_text(encoding="utf-8")
    if re.search(rf"def {re.escape(name)}\.heads\b", whole):
        return
    end = whole.index("\n\n", re.search(rf"^(?:@\[.*?\] )?def {re.escape(name)} : CRule", whole, re.M).start())
    whole = (whole[:end] + f"\n\n/-- The heads `{name}` uses, with their registered meanings. -/\n"
             f"noncomputable def {name}.heads : List OSR.HeadSem := []" + whole[end:])
    if "import OSR.HeadSemantics\n" not in whole:
        whole = whole.replace("public import ", "public import OSR.HeadSemantics\npublic import ", 1)
    files[path] = whole


def ranged_files(files: dict, layout: list[list[str]]) -> None:
    """Add to `files` the statements and notes that data/condition-ranges.tsv changes."""
    rows = {c[0]: c for c in layout}
    list_idx = load_tsv_index(ROOT / "data" / "rubi-rules.tsv")
    rel_idx = load_tsv_index(ROOT / "data" / "rubi-release-rules.tsv")
    notes = rule_notes.read()

    def flat(t):
        return re.sub(r"\.int\((-?\d+)\)", r".int\1", re.sub(r"\s+", "", t)).replace("]++[", ",")
    for i, rs in RANGES.items():
        if i not in rows:
            raise ValueError(f"{RANGES_PATH.name}: no such rule: {i}")
        path, text, old = stated_rule(rows[i])
        main = text if "legacyId" in text else stated_rule(rows[i.removesuffix("_nondegenerate")])[1]
        legacy = legacy_id(rows[i], main)
        where, n = legacy.split(":", 1)[1].rsplit(":", 1)
        src = (rel_idx[(where.removesuffix(".m"), int(n))] if legacy.startswith("rubi@")
               else list_idx[(where, int(n))])
        d, rubi = translate_rule(src[1:], legacy, i), translate_rule(src[1:], legacy)
        # A condition of the rule that the statement did without stays out.
        keep = [c for c in d["conditions"]
                if c in d["ranged"] or c not in rubi["conditions"] or flat(lean_cond(c)) in flat(old)]
        if not any(x.startswith("strengthened:") for x in notes.get(i, [])):  # a variant names its conditions itself
            check_added(i, rs, keep, rubi["conditions"], d["marked"])
        new = "[" + ",\n    ".join(lean_cond(c) for c in keep) + "]"
        if flat(old) != flat(new):
            if old not in text:
                raise ValueError(f"{i} has no line for its conditions; state it again")
            whole = files.get(path) or path.read_text(encoding="utf-8")
            files[path] = whole.replace(text, text.replace(old, new))
        if "'defined'" in str(keep):
            with_heads(files, path, rows[i][4].rsplit(".", 1)[-1])
        gone = ["range", "added: ", "added over "] + ([] if d["signs"] else ["signs: "]) + (
            ["nonzero: "] if any(r[0] in ("pattern", "all") for r in rs) else []) + (
            ["conditions: "] if any(r[0] == "all" for r in rs) else [])
        notes[i] = [x for x in notes.get(i, []) if not x.startswith(tuple(gone))] + range_notes(
            rs, rubi["conditions_text"], not keep)
    if RANGES:
        notes = {i: [x.strip() for x in xs] for i, xs in notes.items()}
        files[rule_notes.PATH] = rule_notes.render(notes, rule_notes.keys())


def without_repeats(conditions: list) -> list:
    """The conditions, each once, and each alternative of a condition once."""
    def literals(c):
        return literals(c[1]) + literals(c[2]) if c[0] == "or" else [c]
    out = []
    for c in conditions:
        lits = list({repr(l): l for l in literals(c)}.values())
        for l in lits[1:]:
            lits[0] = ("or", lits[0], l)
        out.append(lits[0])
    return list({repr(c): c for c in out}.values())


def case_condition(legacy: str) -> tuple | None:
    """The condition of EARLIER_RULES or EVALUATED_FIRST, with its finding."""
    if legacy in EARLIER_RULES:
        cond, rule, instances, words = EARLIER_RULES[legacy]
        return cond, (f"earlier rule: RUBI tries {rule} first, and it takes the instances with "
                      f"{instances}; so the statement has the condition {words}.")
    if legacy in EVALUATED_FIRST:
        cond, why, words = EVALUATED_FIRST[legacy]
        return cond, f"evaluation: {why}; so the statement has the condition {words}."
    return None


def function_names(e) -> set[str]:
    """The function metavariables of an expression."""
    if not isinstance(e, (tuple, list)):
        return set()
    return ({e[1]} if e and e[0] == "fn" else set()).union(*map(function_names, e))


def domain_terms(d: dict, terms: list, table: str) -> list:
    """The `terms` (FullForm) of `table`, which name points left out of the rule."""
    ctx = Ctx(d["x"])
    ctx.v2 = True
    ctx.funcs = function_names(d["body"]) | {  # with the constants that a condition gives a value
        f for c in d["conditions"] if c[0] in ("ne", "eq") for f in function_names(c[1:])}
    if not d["v2"]:  # points left out are themselves a core v2 construct
        d["v2"], d["heads"] = True, []
    out = [conv(si.parse_full_form(t), ctx, False) for t in terms]
    for e in out:
        names = set(expr_vars(e))
        if d["x"] not in names or not names - {d["x"]} <= set(d["independent"]):
            raise ValueError(f"{table}: {expr_text(e)} does not fit the rule {d['body']}")
    return out


def leave_out_cuts(d: dict, real: list, complex_: list, why: str, extent: str = _JUMPS) -> None:
    """Leave out branch cuts, in the statement and with a finding."""
    d["off_cut_real"] = domain_terms(d, real, "BRANCH_CUTS")
    d["off_cut_complex"] = domain_terms(d, complex_, "BRANCH_CUTS")
    d["shapes"] = d["shapes"] + [f"branch cut left out: {why}{extent}"]


def exclude_points(d: dict, terms: list, why: str) -> None:
    """Leave out the zeros of `terms` (FullForm), in the statement and with a finding."""
    d["excluded"] = domain_terms(d, terms, "EXCLUDED_POINTS")
    d["shapes"] = d["shapes"] + [f"points left out: {why}"]


def generate(export_dir: pathlib.Path):
    targets, layout = plan(export_dir)
    list_idx = load_tsv_index(ROOT / "data" / "rubi-rules.tsv")
    rel_idx = load_tsv_index(ROOT / "data" / "rubi-release-rules.tsv")
    stated, unsupported = [], []
    for r in targets:
        kind, path, n = r.name_loc
        src = rel_idx[(path, n)] if kind == "r" else list_idx[(path, n)]
        try:
            d = translate_rule(src[1:], r.legacy, r.id)
            if d["undecided"]:
                raise Unsupported("undecided test", undecided_reason(d["undecided"]))
            if d["v2"]:
                d["real_empty"] = REAL_EMPTY.get(r.id)
            stated.append((r, d))
        except Unsupported as u:
            program = rewriting_program(*(si.parse_full_form(t) for t in (src[1], src[3])))
            unsupported.append((r, Unsupported(program) if program else u))
    return targets, stated, unsupported, layout


def undecided_reason(tests: list) -> str:
    """Why a rule with these tests waits: RUBI also accepts them when it cannot decide them, and uses
    them to choose between forms of a result. A row in data/condition-ranges.tsv leaves them out."""
    names = sorted({f"Not[{c[1][0]}]" if c[0] == "Not" else c[0] for c in tests})
    return (f"the conditions contain {and_list(names)}, which RUBI also accepts for a symbol whose sign it "
            "does not know; the rule needs a row in data/condition-ranges.tsv with the condition that its "
            "formula needs")


def rewriting_program(P, R) -> str | None:
    """The program of a rule that only rewrites an arbitrary integrand, or None."""
    if P[1] != "u_":
        return None
    def programs(t):
        if isinstance(t, list):
            if t[0] in PROGRAMS:
                yield t[0]
            for a in t[1:]:
                yield from programs(a)
    return next(programs(R), None)


def unsupported_reason(u: Unsupported) -> str:
    what = u.what
    if what in PROGRAMS:
        return (f"not applicable ({GENERATOR}): the rule matches any integrand and only rewrites it with "
                f"RUBI's {what}, which {PROGRAMS[what]}; it makes no claim about particular functions, "
                "so there is nothing to prove")
    if what in UNSUPPORTED_WHY:
        why = UNSUPPORTED_WHY[what]
    elif what in SPECIAL_FUNCTIONS:
        why = f"uses {what}, a function OSR has no semantics for"
    elif u.detail:
        why = f"{u.detail} ({what})" if what not in u.detail else u.detail
    else:
        why = f"uses RUBI's {what}, which OSR has no semantics for"
    return f"unsupported ({GENERATOR}): {why}; missing symbol: {what}"


# The tables of points left out: field of the translated rule -> field of `CRule`.
LEFT_OUT = {"excluded": "excluded", "off_cut_real": "offCutReal", "off_cut_complex": "offCutComplex"}


def stated_left_out(texts) -> dict[str, dict[str, str]]:
    """legacy id -> the fields of `LEFT_OUT` in the statement of the rule, from the texts of the
    `Stated` modules. Variants (`<rule id>_<suffix>`) choose their own and are not included."""
    found = collections.defaultdict(dict)
    for text in texts:
        strings = dict(re.findall(r'^def ([\w.]+) : String := "([^"]*)"', text, re.M))
        text = re.sub(r's!"\{([\w.]+)\}', lambda m: '"' + strings.get(m[1], m[1]), text)  # s!"{name}:2"
        for block in re.split(r"^def ", text, flags=re.M)[1:]:
            head = re.search(r'id := "([^"]*)";?\s+legacyId := some "([^"]*)"', block)
            if head:
                fields = {f: re.search(rf"^  {f} := (\[.*?\])\n(?=  \w+ :=|\n|\Z)", block, re.M | re.S)
                          for f in LEFT_OUT.values()}
                found[head[2]][head[1]] = {f: " ".join(m[1].split()) for f, m in fields.items() if m}
    return {legacy: fields for legacy, ids in found.items() for i, fields in ids.items()
            if not any(i.startswith(other + "_") for other in ids)}


def left_out_differences(stated: dict[str, dict[str, str]], translated: dict[str, dict]) -> list[str]:
    """Where the points a rule leaves out differ between the `Stated` modules and the tables
    BRANCH_CUTS and EXCLUDED_POINTS (`translated`: legacy id -> translated rule)."""
    out = []
    for legacy in sorted(stated.keys() | translated.keys()):
        if legacy not in stated:
            out.append(f"{legacy}: in BRANCH_CUTS or EXCLUDED_POINTS, but not stated")
            continue
        for key, field in LEFT_OUT.items():
            es = translated.get(legacy, {}).get(key)
            want = "[" + ", ".join(" ".join(lean_expr(e).split()) for e in es) + "]" if es else None
            have = stated[legacy].get(field)
            if have != want:
                out.append(f"{legacy}: {field} is {have or 'empty'}, the tables give {want or 'none'}")
    return out


def check_left_out() -> list[str]:
    lists = load_tsv_index(ROOT / "data" / "rubi-rules.tsv")
    release = load_tsv_index(ROOT / "data" / "rubi-release-rules.tsv")
    texts = (p.read_text(encoding="utf-8") for p in (ROOT / "OSR" / "Rubi").rglob("Stated*.lean"))
    translated = {}
    for legacy in BRANCH_CUTS.keys() | EXCLUDED_POINTS.keys():
        path, n = legacy.split(":", 1)[1].rsplit(":", 1)
        index = release if legacy.startswith("rubi@") else lists
        src = index.get((path, int(n))) or index[(path.removesuffix(".m"), int(n))]
        translated[legacy] = translate_rule(src[1:], legacy)
    return left_out_differences(stated_left_out(texts), translated)


def variants_without_row(layout_ids) -> list[str]:
    """The variants (`<rule id>_<suffix>`) of a rule with a real row in data/no-instance.tsv that
    have no such row themselves: the status page would call them unproved over ℝ."""
    return sorted(i for i in layout_ids if i not in REAL_EMPTY
                  and any(i.startswith(base + "_") for base in REAL_EMPTY))


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("export", nargs="?", type=pathlib.Path, default=ROOT / "generated")
    ap.add_argument("--write", action="store_true", help="add the rules to the sources")
    ap.add_argument("--check", action="store_true",
                    help="fail if --write would change a file, or if a variant of a rule "
                         "with no instance over ℝ has no row in data/no-instance.tsv, if "
                         "data/special-case-variants.tsv names a rule that does not exist, or if a "
                         "stated rule leaves out other points than BRANCH_CUTS and EXCLUDED_POINTS say")
    ap.add_argument("--report", action="store_true", help="print counts per category")
    a = ap.parse_args(argv)
    missing = [f for f in ("integration.osr.json", "integration.report.json")
               if not (a.export / f).exists()]
    if missing:
        ap.error(f"{a.export} has no {' or '.join(missing)}: run `just export` first, or give the "
                 "directory of an export as the argument")
    targets, stated, unsupported, layout = generate(a.export)
    files = render_all(stated, unsupported, layout)
    if not stated:
        ranged_files(files, layout)
    files = {p: text for p, text in files.items()
             if not p.exists() or p.read_text(encoding="utf-8") != text}
    if a.report or not (a.write or a.check):
        print_report(targets, stated, unsupported)
    if a.check:
        for p in files:
            print(f"differs: {p.relative_to(ROOT)}")
        ids = [line.split("\t")[0] for line in
               (ROOT / "data" / "layout-v2.tsv").read_text(encoding="utf-8").splitlines()]
        missing = variants_without_row(ids)
        for i in missing:
            print(f"no row in data/no-instance.tsv: {i}, but its rule has one for the real domain")
        unknown = sorted(set(si.load_special_cases()) - set(ids))
        for i in unknown:
            print(f"no such rule: {i} (data/special-case-variants.tsv)")
        left_out = check_left_out()
        for line in left_out:
            print(f"points left out differ: {line}")
        if files or missing or unknown or left_out:
            return 1
        print("up to date")
    if a.write:
        for p, text in files.items():
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text, encoding="utf-8")
        print(f"wrote {len(files)} files: {len(stated)} rules stated, {len(unsupported)} unsupported")
    return 0


def render_all(stated, unsupported, layout: list[list[str]]) -> dict:
    """The files `--write` writes, with their new text."""
    files = {}
    by_module = collections.defaultdict(list)
    for r, d in stated:
        by_module[r.module].append((r, d))
    rows = list(layout)
    for module, items in by_module.items():
        r0 = items[0][0]
        base = module.replace(".", "/")
        # A new stated module: adding rules to an existing one would rebuild the section's proofs.
        name = next(f"Stated{k}" for k in ["", *range(2, 100)] if not (ROOT / base / f"Stated{k}.lean").exists())
        files[ROOT / base / f"{name}.lean"] = stated_text(r0.home[1].rsplit("/", 1)[-1], r0.ns, items)
        mine = [i for i, c in enumerate(rows) if c[3].startswith(f"{module}.")]
        units = new_units(module, rows, len(items))
        for u in units:
            files[ROOT / (u.replace(".", "/") + ".lean")] = PROOFS_HEADER.format(
                stated=f"{module}.{name}", section=r0.section, ns=r0.ns)
        # A new rule goes after the section's rows.
        at = mine[-1] + 1 if mine else len(rows)
        rows[at:at] = [layout_row(r, f"{module}.{name}", units[i // UNIT])
                       for i, (r, _) in enumerate(items)]
    if stated:
        head = LAYOUT.read_text(encoding="utf-8").splitlines()[:2]
        files[LAYOUT] = "\n".join(head + ["\t".join(c) for c in rows]) + "\n"
        notes = rule_notes.read()
        notes.update({r.id: findings(d) for r, d in stated})
        files[rule_notes.PATH] = rule_notes.render(notes, rule_notes.keys())
    # Rules other than this script's keep their reasons (written by hand) and their order.
    mine = {r.legacy: unsupported_reason(u) for r, u in unsupported}
    done = {r.legacy for r, _ in stated}
    out = []
    for line in NOT_MIGRATED.read_text(encoding="utf-8").splitlines():
        if line.startswith("#") or line == "legacy_id\treason":
            continue
        legacy, reason = line.split("\t")
        if legacy not in done:
            out.append((legacy, mine.pop(legacy, reason)))
    out += mine.items()
    files[NOT_MIGRATED] = NOT_MIGRATED_HEADER + "".join(f"{l}\t{w}\n" for l, w in out)
    return files


def print_report(targets, stated, unsupported):
    c = collections.Counter
    print(f"{len(targets)} rows without a statement: {len(stated)} stated, {len(unsupported)} unsupported")
    print("  previously listed as non-integer powers:", sum(1 for r in targets if r.status[0] == "nm"))
    print("unsupported by missing symbol:")
    for k, v in c(u.what for _, u in unsupported).most_common(60):
        print(f"  {v:5d} {k}")
    feats = c()
    for _, d in stated:
        for k in ("helpers", "roots", "heuristics"):
            if d[k]:
                feats[k] += 1
        for k in ("with", "signs", "uses_nint", "uses_rat"):
            if d[k]:
                feats[k] += 1
        if d["fractional"] or d["nint_exponents"]:
            feats["non-integer powers"] += 1
        feats["shape " + d["shape"]] += 1
        if d.get("v2"):
            feats["core v2"] += 1
            for h in d["heads"]:
                feats["core v2 head " + h] += 1
            if d["funcs"]:
                feats["core v2 function metavariables"] += 1
    for k, v in sorted(feats.items()):
        print(f"  stated with {k}: {v}")


if __name__ == "__main__":
    raise SystemExit(main())
