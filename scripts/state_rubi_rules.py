#!/usr/bin/env python3
"""State the Rubi rules that have no statement yet as OSR v1 rule data.

Reads the vendored rule lists (`data/rubi-rules.tsv`, `data/rubi-release-rules.tsv`)
and an export directory written by `just export` (to know which rules already
have a record), and writes one Lean module per Rubi section,
`OSR/Rubi/Stated/Section<…>.lean` (namespace `OSR.Rubi.Section<…>`), with the
rule declarations and their catalogue entries, all unproved, and
`OSR/Rubi/Stated.lean`, which collects the entries and lists the rules that
cannot be stated (status "unsupported", with the reason and the missing
symbols). It also removes the rules it states from `Integration.notMigrated`.

    python3 scripts/state_rubi_rules.py [EXPORT_DIR] [--write | --check] [--report]

A rule counts as stated when the export has a record for any locator of its
row (see scripts/status_inventory.py) other than the records this script
writes itself, so running it again on a newer export gives the same files.
`--check` regenerates in memory and fails if a file differs; `--report`
prints the counts per category.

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
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import status_inventory as si  # noqa: E402

RELEASE = "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"
GENERATOR = "scripts/state_rubi_rules.py"
STATED_DIR = ROOT / "OSR" / "Rubi" / "Stated"
# Rules stated with the second batch of semantics (LinearQ, TrueQ[$UseGamma], …), kept apart so
# that the modules of OSR/Rubi/Stated/, where proofs are recorded, never change when the
# generator learns a construct.
STATED2_DIR = ROOT / "OSR" / "Rubi" / "Stated2"
AGGREGATE = ROOT / "OSR" / "Rubi" / "Stated.lean"
PRIORITY_BASE = 200000
MAX_CLAUSES = 16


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
    "HypergeometricPFQ", "AppellF1", "ProductLog", "BesselJ", "EulerGamma", "Binomial", "Factorial",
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
# Constructs left unsupported, and why (the reason of `OSR.Rubi.Stated.unsupported`).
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
    "Gamma": "uses Gamma; the complete Gamma function is in Mathlib, but Rubi's two-argument "
             "Gamma[a, z] (the upper incomplete Gamma function) is not, and v1 has no symbol for either",
    "ExpIntegralEi": "uses ExpIntegralEi, which Mathlib does not define and v1 has no symbol for",
    "Erf": "uses Erf, which Mathlib does not define and v1 has no symbol for",
    "Erfc": "uses Erfc, which Mathlib does not define and v1 has no symbol for",
    "Erfi": "uses Erfi, which Mathlib does not define and v1 has no symbol for",
    "Hypergeometric2F1": "uses Hypergeometric2F1; Mathlib has its power series (convergent for "
                         "|z| < 1) but not Rubi's analytic continuation, and v1 has no symbol for it",
}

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

    def sub(self) -> "Ctx":
        """A context for a residual integrand: its own holes, the same reading of variables."""
        inner = Ctx(self.x)
        inner.linear = self.linear
        inner.features = self.features
        inner.freeq = self.freeq
        return inner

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
        return ("var", vname(t))
    head, args = t[0], t[1:]
    if not isinstance(head, str):
        raise Unsupported("a compound head")
    if (head == "Coefficient" and len(args) == 3 and isinstance(args[0], str)
            and vname(args[0]) in ctx.linear and is_x(args[1], ctx) and isinstance(args[2], int)
            and args[2] >= 0):
        cs = ctx.linear[vname(args[0])]
        return ("var", cs[args[2]]) if args[2] < len(cs) else ("int", 0)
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
    if head in ("Int", "Unintegrable", "CannotIntegrate") and len(args) == 2:
        if not in_result:
            raise Unsupported("Int", "an integral outside the result")
        if not (isinstance(args[1], str) and vname(args[1]) == ctx.x):
            raise Unsupported("Int", "an integral in another variable")
        if head != "Int":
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


# -------------------------------------------------------------- conditions

NEGATE = {"EqQ": "NeQ", "NeQ": "EqQ", "LtQ": "GeQ", "GtQ": "LeQ", "GeQ": "LtQ", "LeQ": "GtQ",
          "IntegerQ": "NotIntegerQ", "NotIntegerQ": "IntegerQ", "PosQ": "NotPosQ", "NotPosQ": "PosQ",
          "NegQ": "NotNegQ", "NotNegQ": "NegQ"}
ALIASES = {"Greater": "GtQ", "Less": "LtQ", "GreaterEqual": "GeQ", "LessEqual": "LeQ",
           "Equal": "EqQ", "Unequal": "NeQ"}
LITERALS = {"EqQ", "NeQ", "GtQ", "LtQ", "GeQ", "LeQ", "IntegerQ", "NotIntegerQ", "RationalQ",
            "PosQ", "NegQ", "NotPosQ", "NotNegQ"}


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
        self.options: list = []
        self.form_tests: list = []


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
                raise Unsupported("FreeQ", "FreeQ of a compound term")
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
                    raise Unsupported("Or", "a condition whose normal form is too large")
            return acc
        if h in LITERALS and len(a) in (1, 2):
            if h in ("PosQ", "NegQ"):
                st.signs = True
            if neg:
                if h == "RationalQ":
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


def literal(lit, ctx: Ctx) -> tuple:
    h, a = lit[0], lit[1:]
    c = lambda t: conv(t, ctx, False)  # noqa: E731
    zero = ("int", 0)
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
    if h == "PosQ": return ("gt", c(a[0]), zero)
    if h == "NegQ": return ("gt", zero, c(a[0]))
    if h == "NotPosQ": return ("ge", zero, c(a[0]))
    if h == "NotNegQ": return ("ge", c(a[0]), zero)
    raise Unsupported(h)


def clause_conds(cl, ctx) -> list:
    if len(cl) == 1 and cl[0][0] == "EqQ" and ctx.linear:
        l, r = conv(cl[0][1], ctx, False), conv(cl[0][2], ctx, False)
        if ctx.x in expr_vars(l) + expr_vars(r):
            return identity_conds("EqQ", l, r, ctx)
    acc = literal(cl[0], ctx)
    for lit in cl[1:]:
        acc = ("or", acc, literal(lit, ctx))
    return [acc]


# ------------------------------------------------------------------ rules

def expr_vars(e, out=None) -> list:
    out = [] if out is None else out
    if e[0] == "var":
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


def cond_vars(c, out=None) -> list:
    out = [] if out is None else out
    if c[0] == "or":
        cond_vars(c[1], out)
        cond_vars(c[2], out)
    else:
        for e in c[1:]:
            expr_vars(e, out)
    return out


def expr_ops(e, out: set) -> set:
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


def translate(pattern: str, conditions: str, result: str) -> dict:
    """One rule of the vendored lists -> rule data, or Unsupported."""
    P = si.parse_full_form(pattern)
    C = si.parse_full_form(conditions)
    R = si.parse_full_form(result)
    if not (isinstance(P, list) and P[0] == "Int" and len(P) == 3 and isinstance(P[2], str)):
        raise Unsupported("pattern", "the pattern is not Int[F, x]")
    x = vname(P[2])
    ctx = Ctx(x)
    st = CondState()
    constraints = list(C[1:]) if isinstance(C, list) and C and C[0] == "List" else [C]
    rubi_constraints = constraints
    constraints = linear_variables(P, constraints, R, ctx)
    # With[{q = e, …}, body] and Condition[body, c] in the result
    extra = []
    while isinstance(R, list) and R and R[0] in ("With", "Condition"):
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
    clauses = cnf(constraints + extra, st)
    if st.options:
        ctx.features.add("option")
    if st.form_tests:
        ctx.features.add("form test")
    conds = [cond for cl in clauses for cond in clause_conds(cl, ctx)]
    res = conv(R, ctx, True)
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
    for c in conds:
        for v in cond_vars(c):
            if v not in indep:
                raise Unsupported("condition", f"a condition on {v}, which is not a free parameter")
    holes = [h for h, _ in ctx.holes]
    for v in expr_vars(res):
        if v != x and v not in body_vars and v not in holes:
            raise Unsupported("unbound symbol", f"the result names {v}, which the pattern does not bind")
    for _, H in ctx.holes:
        for v in expr_vars(H):
            if v != x and v not in indep:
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
        for e in (c[1:] if c[0] != "or" else []):
            expr_ops(e, ops)
    frac = sorted(set(fractional_exponents(body, [])))
    nint_exp = sorted({v for cl in clauses for lit in cl if lit[0] == "NotIntegerQ"
                       for v in expr_vars(conv(lit[1], ctx.sub(), False))} & exponent_vars(body, set()))
    independent = [v for v in body_vars if v in indep and v != x] + sorted(
        v for v in indep if v not in body_vars)
    return {
        "x": x, "body": body, "result": res, "integrals": ctx.holes, "substs": ctx.substs,
        "conditions": conds, "independent": independent, "shape": shape,
        "numeric_independent": [v for v in numeric_extra if v in body_vars],
        "eq_independent": eq_extra, "optional": optional, "helpers": sorted(ctx.helpers),
        "roots": sorted(ctx.roots), "with": ctx.with_used,
        "heuristics": st.heuristics, "signs": st.signs,
        "options": st.options, "form_tests": st.form_tests, "linear": dict(ctx.linear),
        "features": sorted(ctx.features),
        "conditions_text": "; ".join(si.full_form_text(c) if hasattr(si, "full_form_text") else ff(c)
                                     for c in rubi_constraints if not (isinstance(c, list) and c[0] == "FreeQ")),
        "fractional": frac, "nint_exponents": nint_exp,
        "complex_unsupported": sorted(o for o in ops if o in ("arccosh", "abs")),
        "uses_nint": any(lit[0] == "NotIntegerQ" for cl in clauses for lit in cl),
        "uses_rat": any(lit[0] == "RationalQ" for cl in clauses for lit in cl),
    }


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
    raise AssertionError(e)


def lean_cond(c) -> str:
    k = c[0]
    if k == "or":
        return f".or ({lean_cond(c[1])}) ({lean_cond(c[2])})"
    if k in ("int", "nint", "rat"):
        return f".{k} {lean_expr(c[1])}"
    return f".{k} {lean_expr(c[1])} {lean_expr(c[2])}"


def and_list(xs: list[str]) -> str:
    xs = list(xs)
    if len(xs) <= 1:
        return "".join(xs)
    if len(xs) == 2:
        return f"{xs[0]} and {xs[1]}"
    return ", ".join(xs[:-1]) + ", and " + xs[-1]


HEURISTIC_FINDING = (
    "heuristic: RUBI's {tests} only steer its choice between rules by the form of terms and have no "
    "fixed mathematical meaning; they are not stated (read as satisfied). A counterexample refutes the "
    "rule as RUBI applies it only if it also passes {them}.")


STATED2_NOTE = (" with its second batch of semantics (LinearQ, D and Coefficient of a linear "
                "term, form tests, user options)")


def findings(rule: dict) -> list[str]:
    out = ["stated: transcribed mechanically by " + GENERATOR
           + (STATED2_NOTE if rule["features"] else "")
           + " from the vendored rule list; no proof or counterexample yet."]
    if rule["integrals"]:
        out.append("recFinding")
    if rule["conditions_text"]:
        out.append(f"condFinding {lean_str(rule['conditions_text'])}")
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
    if rule["heuristics"]:
        tests = [ff(h) for h in rule["heuristics"]]
        out.append(HEURISTIC_FINDING.format(tests=and_list(tests),
                                            them="it" if len(tests) == 1 else "them"))
    for v, cs in sorted(rule["linear"].items()):
        if len(cs) == 2:
            v0, v1 = cs
            out.append(
                f"linear: RUBI's LinearQ[{v}, x] holds when {v} is a polynomial of degree 1 in x "
                f"(PolyQ[{v}, x, 1]: degree 1 and NeQ[Coefficient[{v}, x, 1], 0]). Every such {v} has "
                f"the value {v0} + {v1} x with {v0} and {v1} free of x, so {v} is stated as {v0} + {v1} x "
                f"with {v0} and {v1} independent of x and the condition {v1} ≠ 0 (relation1#neq, read on "
                f"values as NeQ is); Coefficient[{v}, x, k] is read as {v0}, {v1} or 0 for k = 0, 1 or "
                f"more.")
        else:
            v0, v1, v2 = cs
            out.append(
                f"quadratic: RUBI's QuadraticQ[{v}, x] holds when {v} is a polynomial of degree 2 in x "
                f"(PolyQ[{v}, x, 2]) that is not a monomial c x^2 (Coefficient[{v}, x, 0] and "
                f"Coefficient[{v}, x, 1] not both the literal 0). Every such {v} has the value "
                f"{v0} + {v1} x + {v2} x^2 with {v0}, {v1} and {v2} free of x, so {v} is stated so, with "
                f"{v0}, {v1} and {v2} independent of x and the conditions {v2} ≠ 0 and ({v0} ≠ 0 or "
                f"{v1} ≠ 0), read on values as NeQ is; Coefficient[{v}, x, k] is read as {v0}, {v1}, "
                f"{v2} or 0 for k = 0, 1, 2 or more.")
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
    if rule["complex_unsupported"]:
        syms = [{"arccosh": "transc1#arccosh", "abs": "arith1#abs"}[o] for o in rule["complex_unsupported"]]
        out.append(f"complex: unsupported. The pinned registry has no complex interpretation for {and_list(syms)}.")
    if rule["optional"]:
        vs = [v + "." for v in rule["optional"]]
        out.append(f"optionalFinding {lean_str(and_list(vs).replace(', and ', ' and '))}"
                   + (" (plural := false)" if len(vs) == 1 else ""))
    return out


def lean_finding(f: str) -> str:
    if f == "recFinding":
        return "recFinding"
    if f.startswith("condFinding ") or f.startswith("optionalFinding "):
        return f
    return lean_str(f)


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


def plan_names(rows: list[Row], dup_numbers: set[str], taken_ids: set[str]):
    for r in rows:
        kind, path, n = r.name_loc
        digits = section_digits(path)
        if kind == "r":
            r.decl = f"r{digits.replace('_', '')}c{n}"
            r.id = f"integration.release4173_{digits}_r{n}"
            r.legacy = f"rubi@{RELEASE}:{path}.m:{n}"
            r.description = f"Rubi 4.17.3.0 {si.split_section(path)[0]} #{n}"
        else:
            r.decl = f"rubi{digits.replace('_', '')}r{n}"
            r.id = f"integration.rubi_{digits}_r{n}"
            r.legacy = f"rubi:{path}:{n}"
            r.description = f"RUBI {si.split_section(path)[0]} #{n}"
        if r.id in taken_ids:
            # another section (of the other numbering) has the same number
            suf = module_suffix(path)
            r.id = r.id.replace(f"_{digits}_r", f"_{digits}_{suf}_r")
            r.decl = r.decl + suf.capitalize()
        if r.id in taken_ids:
            raise SystemExit(f"duplicate id {r.id} for {path}:{n}")
        taken_ids.add(r.id)
        r.locator = f"{path}.m#{n}"
        hpath = r.home[1]
        mod = "Section" + section_digits(hpath)
        if r.home_old and si.split_section(hpath)[0] in dup_numbers:
            mod += "List"
        r.module = mod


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
    # This script's own records do not count as statements.
    own_marker = "stated: transcribed mechanically by " + GENERATOR
    own = {r["id"] for r in export["rules"] if any(own_marker in f for f in r.get("findings", []))}
    if own:
        export = dict(export, rules=[r for r in export["rules"] if r["id"] not in own])
        # Their records under extensions go too: an extension record alone may
        # cover only one domain.
        extensions = [dict(e, records=[r for r in e["records"] if r["id"] not in own])
                      for e in extensions]
        data, rows = build_rows(export, report, rules, release_rules, extensions)
    # Not-migrated entries for rules this script states or marks unsupported are
    # dropped as well, so the same rows are chosen on every run.
    own_unsupported = re.compile(r"^unsupported \(" + re.escape(GENERATOR))
    if any(own_unsupported.match(x["reason"]) for x in report["not_migrated"]):
        report = dict(report, not_migrated=[x for x in report["not_migrated"]
                                            if not own_unsupported.match(x["reason"])])
        data, rows = build_rows(export, report, rules, release_rules, extensions)
    taken = {r["id"] for r in export["rules"]}
    targets = [r for r in rows if r.status[0] in ("ns", "nm") and r.status[1] in ("ns", "nm")]
    plan_names(targets, dup_numbers, taken)
    return targets, report


# ---------------------------------------------------------------- output

HEADER_NOTE = (
    "Generated by `{gen}` from `data/rubi-rules.tsv` and `data/rubi-release-rules.tsv`.\n"
    "Each rule is stated as RUBI states it (docs/integration.md, Encoding; docs/fork-changes.md,\n"
    "Mechanically stated rules) and is unproved. Proofs and counterexamples go in the hand-written\n"
    "section module; when one is added, the entry's status here is edited by hand.")


ENTRY_STATUS = re.compile(r"\{ rule := (\w+), ruleDecl := ``\1, (.*?),\n    findings := \[", re.S)
NEW_STATUS = "proofs := [], unproved := [{}]"


def kept_statuses(path: Path) -> dict:
    """The status fields of the entries of an existing module, by declaration.

    A rule's proofs, counterexamples and unproved domains are edited by hand
    once it is proved or refuted; a new run keeps them."""
    if not path.exists():
        return {}
    return {m.group(1): m.group(2) for m in ENTRY_STATUS.finditer(path.read_text(encoding="utf-8"))}


HEADER_NOTE2 = (
    "Generated by `{gen}` from `data/rubi-rules.tsv` and `data/rubi-release-rules.tsv`, with the\n"
    "generator's second batch of semantics (docs/fork-changes.md, Mechanically stated rules): these\n"
    "rules use a construct the first batch (`OSR/Rubi/Stated/`) has no reading for. Each rule is\n"
    "unproved when stated; proofs and counterexamples go in the hand-written section module, and the\n"
    "entry's status here is edited by hand.")


def entries_name(second: bool) -> str:
    return "stated2Entries" if second else "statedEntries"


def render_module(module: str, title: str, items: list, kept: dict | None = None,
                  second: bool = False) -> str:
    kept = kept or {}
    name = entries_name(second)
    lines = ["module", "", "public import OSR.Rubi.Stated.Common", "", "@[expose] public section", "",
             f"/-! # RUBI {title}: mechanically stated rules"
             + (", second batch" if second else ""), "",
             (HEADER_NOTE2 if second else HEADER_NOTE).format(gen=GENERATOR), "-/", "",
             f"namespace OSR.Rubi.{module}", "",
             "open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common", ""]
    for r, d in items:
        lines.append(f"/-- {r.description} -/")
        lines.append(f"def {r.decl} : CRule where")
        lines.append(f"  id := {lean_str(r.id)}; legacyId := some {lean_str(r.legacy)}")
        lines.append(f"  shape := .{d['shape']}; x := {lean_str(d['x'])}")
        lines.append(f"  body := {lean_expr(d['body'])}")
        lines.append(f"  result := {lean_expr(d['result'])}")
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
        lines.append(f"  priority := {PRIORITY_BASE + r.idx}")
        lines.append(f"  description := {lean_str(r.description)}")
        if r.name_loc[0] == "r":
            lines.append(f"  provenance := release {lean_str(r.locator)}")
        elif r.name_loc[0] == "l":
            lines.append(f"  provenance := migratedList {lean_str(r.legacy)} {lean_str(r.locator)}")
        else:
            lines.append(f"  provenance := migrated {lean_str(r.legacy)} {lean_str(r.locator)}")
        lines.append("")
    lines.append("/-- Catalogue entries of the mechanically stated rules. -/")
    lines.append(f"def {name} : List CEntry := [")
    ents = []
    for r, d in items:
        unproved = ".real" if d["complex_unsupported"] else ".real, .complex"
        fs = ",\n      ".join(lean_finding(f) for f in findings(d))
        status = kept.get(r.decl, NEW_STATUS.format(unproved))
        ents.append(f"  {{ rule := {r.decl}, ruleDecl := ``{r.decl}, {status},\n"
                    f"    findings := [{fs}] }}")
    lines.append(",\n".join(ents) + "]")
    lines.append("")
    lines.append(f"theorem {name}_wellFormed : ∀ e ∈ {name},")
    lines.append("    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then e.rule.recOk "
                 "else e.rule.wellFormed) = true := by")
    lines.append("  intro e he")
    lines.append(f"  simp only [{name}, List.mem_cons, List.mem_nil_iff, or_false] at he")
    alts = " | ".join(["rfl"] * len(items))
    wrapped = []
    cur = "  rcases he with "
    for tok in alts.split(" "):
        if len(cur) + len(tok) + 1 > 100:
            wrapped.append(cur.rstrip())
            cur = "    "
        cur += tok + " "
    wrapped.append(cur.rstrip() + (" <;> decide" if len(items) > 1 else ""))
    if len(items) == 1:
        lines.append("  subst he")
        lines.append("  decide")
    else:
        lines.extend(wrapped)
    lines.append("")
    lines.append(f"end OSR.Rubi.{module}")
    return "\n".join(lines) + "\n"


COMMON = """module

public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance

@[expose] public section

/-! # Shared definitions of the mechanically stated RUBI rules

Provenance helpers for `OSR/Rubi/Stated/Section*.lean`, written by
`{gen}`. -/

namespace OSR.Rubi.Stated.Common

open OSR OSR.Calculus

export OSR.IntegrationNum1.Helpers (migrated)

/-- The OpenSymbolicRules/Integration commit the vendored rule lists come from. -/
def listRev : String := "cdbe5b767c3c3eb44bd3e1ad1c7499007406ead5"

/-- Provenance of a rule of the list numbered by the conversion (a rule later
than Rubi 4.16.1). -/
def migratedList (legacy rubi : String) : Provenance :=
  {{ method := .derived,
    sources := [
      {{ name := OSR.IntegrationNum1.Helpers.repo, locator := legacy, revision := some listRev,
        license := some "MIT" }},
      {{ name := "Rubi", locator := rubi, revision := some "4.17.3.0", license := some "MIT" }}] }}

/-- Provenance of a rule of the Rubi 4.17.3.0 release. -/
def release (rubi : String) : Provenance :=
  {{ method := .derived,
    sources := [{{ name := "Rubi", locator := rubi, revision := some "{rel}", license := some "MIT" }}] }}

end OSR.Rubi.Stated.Common
"""


def render_aggregate(modules: list[str], unsupported: list, stated_legacy: list,
                     modules2: list[str] | None = None) -> str:
    modules2 = modules2 or []
    lines = ["module", ""]
    lines += [f"public import OSR.Rubi.Stated.{m}" for m in modules]
    lines += [f"public import OSR.Rubi.Stated2.{m}" for m in modules2]
    lines += ["", "@[expose] public section", "",
              "/-! # Mechanically stated RUBI rules", "",
              f"Generated by `{GENERATOR}`: the catalogue entries of `OSR/Rubi/Stated/`, and the",
              "rules that cannot be stated, with the reason and the missing symbols (status",
              "\"unsupported\" in the status inventory). -/", "",
              "namespace OSR.Rubi.Stated", "", "open OSR OSR.Calculus", ""]
    def entry_list(name: str, doc: str, names: list[str]) -> None:
        lines.append(f"/-- {doc} -/")
        lines.append(f"def {name} : List CEntry :=")
        if names:
            # right-nested, so that membership splits into a right-nested disjunction
            lines.append("  " + " ++\n  (".join(names) + ")" * (len(names) - 1))
        else:
            lines.append("  []")
        lines.append("")
        lines.append(f"theorem {name}_wellFormed : ∀ e ∈ {name},")
        lines.append("    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then "
                     "e.rule.recOk else e.rule.wellFormed) = true := by")
        lines.append("  intro e he")
        lines.append(f"  simp only [{name}, List.mem_append] at he")
        lines.append("  rcases he with " + " | ".join("h" for _ in names))
        lines.extend(f"  · exact {n}_wellFormed e h" for n in names)
        lines.append("")

    first = [f"OSR.Rubi.{m}.statedEntries" for m in modules]
    second = [f"OSR.Rubi.{m}.stated2Entries" for m in modules2]
    if not second:
        entry_list("entries", "The entries of every stated section.", first)
    else:
        # Two lists: one right-nested append of every section exceeds simp's recursion depth.
        entry_list("entries1", "The entries of every section stated by the first batch.", first)
        entry_list("entries2", "The entries of every section stated by the second batch.", second)
        lines.append("/-- The entries of every stated section. -/")
        lines.append("def entries : List CEntry := entries1 ++ entries2")
        lines.append("")
        lines.append("theorem entries_wellFormed : ∀ e ∈ entries,")
        lines.append("    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then "
                     "e.rule.recOk else e.rule.wellFormed) = true := by")
        lines.append("  intro e he")
        lines.append("  rcases List.mem_append.1 he with h | h")
        lines.append("  · exact entries1_wellFormed e h")
        lines.append("  · exact entries2_wellFormed e h")
        lines.append("")
    lines.append("/-- Legacy ids of the stated rules; `Integration.notMigrated` drops them. -/")
    lines.append("def statedLegacyIds : List String := entries.filterMap (·.rule.legacyId)")
    lines.append("")
    # A list literal of a few thousand elements exceeds the elaborator's
    # recursion depth: write it in parts.
    parts = [unsupported[i:i + 400] for i in range(0, len(unsupported), 400)] or [[]]
    for i, part in enumerate(parts):
        lines.append(f"/-- Part {i + 1} of `unsupported`. -/")
        lines.append(f"def unsupported{i + 1} : List (String × String) := [")
        lines.append(",\n".join(f"  ({lean_str(l)},\n    {lean_str(w)})" for l, w in part) + "]")
        lines.append("")
    lines.append("/-- Rules that cannot be stated in OSR v1: legacy id and reason. -/")
    lines.append("def unsupported : List (String × String) :=")
    lines.append("  " + " ++ ".join(f"unsupported{i + 1}" for i in range(len(parts))))
    lines.append("")
    lines.append("end OSR.Rubi.Stated")
    return "\n".join(lines) + "\n"


def plan_extend(export_dir: pathlib.Path):
    """The --extend plan: the rows this script lists as unsupported in the export (and the rows
    of its own second-batch records), with no other record. The first-batch modules and their
    rules are left as they are."""
    export = json.loads((export_dir / "integration.osr.json").read_text(encoding="utf-8"))
    report = json.loads((export_dir / "integration.report.json").read_text(encoding="utf-8"))
    rules = si.load_rules(ROOT / "data" / "rubi-rules.tsv")
    release_rules = si.load_rules(ROOT / "data" / "rubi-release-rules.tsv")
    extensions = si.load_extensions(export_dir)
    nums = collections.defaultdict(set)
    for path, *_ in rules + release_rules:
        nums[si.split_section(path)[0]].add(path)
    dup_numbers = {n for n, ps in nums.items() if len(ps) > 1}
    marker2 = "stated: transcribed mechanically by " + GENERATOR + STATED2_NOTE
    own2 = {r["id"] for r in export["rules"] if any(marker2 in f for f in r.get("findings", []))}
    export = dict(export, rules=[r for r in export["rules"] if r["id"] not in own2])
    extensions = [dict(e, records=[r for r in e["records"] if r["id"] not in own2])
                  for e in extensions]
    data, rows = build_rows(export, report, rules, release_rules, extensions)
    own_unsupported = re.compile(r"^unsupported \(" + re.escape(GENERATOR))
    targets = [r for r, d in zip(rows, data["rows"]) if not r.recs and (
        r.status == ("ns", "ns") or (r.status == ("x", "x") and own_unsupported.match(d.get("why", ""))))]
    taken = {r["id"] for r in export["rules"]}
    plan_names(targets, dup_numbers, taken)
    return targets, report


def first_batch_modules() -> list[str]:
    """The first-batch modules the aggregate imports now."""
    text = AGGREGATE.read_text(encoding="utf-8")
    return re.findall(r"^public import OSR\.Rubi\.Stated\.(\w+)$", text, re.M)


def generate(export_dir: pathlib.Path, extend: bool = False):
    targets, report = plan_extend(export_dir) if extend else plan(export_dir)
    list_idx = load_tsv_index(ROOT / "data" / "rubi-rules.tsv")
    rel_idx = load_tsv_index(ROOT / "data" / "rubi-release-rules.tsv")
    stated, unsupported = [], []
    for r in targets:
        kind, path, n = r.name_loc
        src = rel_idx[(path, n)] if kind == "r" else list_idx[(path, n)]
        try:
            d = translate(*src[1:])
            stated.append((r, d))
        except Unsupported as u:
            unsupported.append((r, u))
    return targets, stated, unsupported, report


def unsupported_reason(u: Unsupported) -> str:
    what = u.what
    if what in UNSUPPORTED_WHY:
        why = UNSUPPORTED_WHY[what]
    elif what in SPECIAL_FUNCTIONS:
        why = f"uses {what}, a function OSR has no semantics for"
    elif u.detail:
        why = f"{u.detail} ({what})" if what not in u.detail else u.detail
    else:
        why = f"uses RUBI's {what}, which OSR has no semantics for"
    return f"unsupported ({GENERATOR}): {why}; missing symbol: {what}"


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("export", nargs="?", type=pathlib.Path, default=ROOT / "generated")
    ap.add_argument("--write", action="store_true", help="write the Lean modules")
    ap.add_argument("--check", action="store_true", help="fail if a written module differs")
    ap.add_argument("--report", action="store_true", help="print counts per category")
    ap.add_argument("--extend", action="store_true",
                    help="state only the rules the export lists as unsupported, in OSR/Rubi/Stated2/, "
                         "and rewrite the aggregate; leave OSR/Rubi/Stated/ as it is")
    a = ap.parse_args(argv)
    targets, stated, unsupported, report = generate(a.export, a.extend)
    files = render_all(stated, unsupported, first_batch_modules() if a.extend else None)
    if a.report or not (a.write or a.check):
        print_report(targets, stated, unsupported)
    if a.check:
        bad = [p for p, text in files.items() if not p.exists() or p.read_text(encoding="utf-8") != text]
        present = set(STATED2_DIR.glob("*.lean")) if STATED2_DIR.exists() else set()
        if not a.extend and STATED_DIR.exists():
            present |= set(STATED_DIR.glob("*.lean"))
        extra = sorted(present - set(files))
        for p in bad + extra:
            print(f"differs: {p.relative_to(ROOT)}")
        if bad or extra:
            return 1
        print(f"{len(files)} files up to date")
    if a.write:
        STATED_DIR.mkdir(parents=True, exist_ok=True)
        STATED2_DIR.mkdir(parents=True, exist_ok=True)
        dirs = [STATED2_DIR] if a.extend else [STATED_DIR, STATED2_DIR]
        for p in sorted({q for d in dirs for q in d.glob("*.lean")} - set(files)):
            p.unlink()
        for p, text in files.items():
            if not p.exists() or p.read_text(encoding="utf-8") != text:
                p.write_text(text, encoding="utf-8")
        print(f"wrote {len(files)} files: {len(stated)} rules stated, {len(unsupported)} unsupported")
    return 0


def module_key(m: str) -> list:
    return [int(t) if t.isdigit() else t for t in re.findall(r"\d+|\D+", m)]


def render_all(stated, unsupported, first_modules: list[str] | None = None) -> dict:
    """The generated files. With `first_modules` (the --extend mode), only the second-batch
    modules and the aggregate are rendered, and the aggregate imports `first_modules` from
    OSR/Rubi/Stated/ as they are."""
    by_module = collections.defaultdict(list)
    by_module2 = collections.defaultdict(list)
    titles = {}
    for r, d in stated:
        (by_module2 if d["features"] else by_module)[r.module].append((r, d))
        titles[r.module] = r.home[1].rsplit("/", 1)[-1]
    files = {}
    if first_modules is None:
        modules = sorted(by_module, key=module_key)
        files[STATED_DIR / "Common.lean"] = COMMON.format(gen=GENERATOR, rel=RELEASE)
        for m in modules:
            path = STATED_DIR / f"{m}.lean"
            files[path] = render_module(m, titles[m], by_module[m], kept_statuses(path))
    else:
        if by_module:
            raise SystemExit("--extend: rules the first batch states: "
                             + ", ".join(r.id for items in by_module.values() for r, _ in items))
        modules = first_modules
    modules2 = sorted(by_module2, key=module_key)
    for m in modules2:
        path = STATED2_DIR / f"{m}.lean"
        files[path] = render_module(m, titles[m], by_module2[m], kept_statuses(path), second=True)
    unsup = [(r.legacy, unsupported_reason(u)) for r, u in unsupported]
    stated_legacy = [r.legacy for r, _ in stated]
    files[AGGREGATE] = render_aggregate(modules, unsup, stated_legacy, modules2)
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
        if d["complex_unsupported"]:
            feats["complex unsupported"] += 1
        feats["shape " + d["shape"]] += 1
    for k, v in sorted(feats.items()):
        print(f"  stated with {k}: {v}")


if __name__ == "__main__":
    raise SystemExit(main())
