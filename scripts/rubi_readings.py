"""Further readings of RUBI's tests and programs, for the rules the other readings leave unstated.

`scripts/state_rubi_rules.py` calls `apply` last, after `scripts/rubi_shapes.py`.  A reading here
rewrites the parsed rule (pattern, conditions, result) into one the generator can state, and records
one finding, which says where it is more general than RUBI's rule (docs/fork-changes.md, "Further
readings").  A rule that needs its own text is in `scripts/rubi_restated.py`.
"""

from __future__ import annotations

from rubi_restated import RESTATED, term
from rubi_shapes import (DROPPED, DROPPED_NEGATIVE, Shapes, heads, infix, name, names, replace, rewrite,
                         times, walk)

# The heads these readings add to the generator's table: symbol -> (constant, module, domains).
HEADS = {
    f"osr1#{s}": (f"OSR.Heads.{s}", "OSR.Heads.Comparison", ("real", "complex"))
    for s in ("agree", "apart", "above", "differentiable", "piecewiseLinear")}
HEADS["osr1#defined_near"] = ("OSR.Heads.definedNear", "OSR.Heads.DomainConditions", ("real", "complex"))
HEADS["osr1#open_domain"] = ("OSR.Heads.openDomain", "OSR.Heads.DomainConditions", ("real", "complex"))
HEADS["osr1#nonconstant"] = ("OSR.Heads.nonconstant", "OSR.Heads.Nonconstant", ("real", "complex"))
HEADS["combinat1#binomial"] = ("OSR.Heads.binomial", "OSR.Heads.Binomial", ("real", "complex"))
# The conditions on functions of x that become predicate heads.
PREDICATES = {"AgreeQ": "osr1#agree", "ApartQ": "osr1#apart", "AboveQ": "osr1#above", "StatedAboveQ": "osr1#above",
              "DifferentiableQ": "osr1#differentiable", "PiecewiseLinearQ": "osr1#piecewiseLinear",
              "DefinedNearQ": "osr1#defined_near", "OpenDomainQ": "osr1#open_domain", "NonconstantQ": "osr1#nonconstant"}

# Tests that the identity of a rule does not need.
TESTS = {"PerfectSquareQ", "AtomQ", "ProductQ", "FractionalPowerFactorQ", "MonomialQ", "QuadraticProductQ",
         "PowerOfLinearQ", "PowerOfLinearMatchQ", "GeneralizedBinomialQ", "GeneralizedBinomialMatchQ",
         "PseudoBinomialPairQ", "SumQ", "IntegralFreeQ"}
# RUBI's programs that return their argument written differently: program -> its value.
VALUES = {
    "PolynomialDivide": lambda u, v, *_: ["Multiply", u, ["Power", v, -1]],
    "RationalFunctionExpand": lambda u, *_: u, "FunctionExpand": lambda u: u,
    "NormalizePowerOfLinear": lambda u, *_: u, "NormalizePseudoBinomial": lambda u, *_: u,
    "NormalizeIntegrand": lambda u, *_: u,
    "ExpandTrigExpand": lambda u, F, v, m, n, *_: ["Multiply", u, ["Power", [F, ["Multiply", n, v]], m]],
}
# RUBI's rules whose FreeQ test leaves out an exponent: rule -> the exponent.
NOT_FREE = {"4.5.9 #25": "p", "4.5.9 #26": "p", "3.4 #33": "q", "3.4 #38": "q", "5.3.2 #23": "m",
            "5.3.2 #24": "m", "1.1.2.9 #154": "p", "1.2.1.3 #8": "p", "1.2.1.3 #153": "p", "1.2.3.4 #89": "q",
            "9.2 #16": "n"}
# RUBI's rules whose result names a symbol u that the pattern does not bind.
STRAY_FACTOR = {"4.1.9 #3", "4.1.9 #4", "4.5.9 #3", "4.5.9 #4"}
# Rules whose test MemberQ[{…}, x] names x where the function F is meant.
MEMBER_OF_X = {"8.4 #27", "8.5 #27"}
# Conditions that come from an earlier rule, which takes the other instances.
_GCD = ("EqQ[GCD[m + 1, n], 1]", "earlier rule: RUBI tries {0} first, and it takes the instances where m + 1 "
        "and n have a common divisor; so the statement has the condition gcd(m + 1, n) = 1, which makes m "
        "even (the rule takes (-1)^(m/2) and is wrong for an odd m).")
EARLIER = {k: (_GCD[0], _GCD[1].format(first)) for k, first in (
    ("1.1.3.2 #114", "1.1.3.2 #87"), ("1.1.3.2 #115", "1.1.3.2 #87"),
    ("1.1.3.2 #37*", "1.1.3.2 #17"), ("1.1.3.2 #38*", "1.1.3.2 #17"))}
# Rules whose formula holds with any square or cube root r/s (or r) of the term, whatever its sign: rule ->
# the one of r and s that the formula needs to be nonzero ("": none).
ANY_ROOT = {f"{s} #{n}": c for s, c, ns in (
    ("1.1.1.2", "r", (34, 35, 36, 37)), ("1.1.3.1", "r", (53, 54, 56)), ("1.1.3.1", "s", (57, 58)),
    ("1.1.3.1", "r", ("8*", "9*", "10*", "11*", 67, 68, 69, 70)), ("1.1.3.2", "s", (89, 90, 93)),
    ("1.1.3.2", "r", (92, 94, 95)), ("1.1.3.7", "s", (21, 22)), ("1.1.3.7", "r", (39, 41)),
    ("1.2.1.1", "r", (16,)), ("1.4.3", "r", (58, 59, 60, 61)), ("6.7.9", "", (5, 6))) for n in ns}
# Those that hold for any two constants r and s, whether r/s is the root or not.
ANY_CONSTANTS = {"1.1.3.1 #53", "1.1.3.2 #89", "1.1.3.2 #94", "1.1.3.2 #95", "1.1.3.7 #39", "1.1.3.7 #41"}
# Constants RUBI's With binds and tests with FreeQ: rule -> [(wildcard, its value)], the constants, the test.
_LINES = "(a + b*x)*(c + d*x)"
CONSTANTS = {
    "3.2.3 #17": ([("v", "1 + g*(a + b*x)/(c + d*x)"), ("u", f"h/({_LINES})")], ["g", "h"]),
    "3.2.3 #18": ([("v", f"k/({_LINES})")], ["k"]),
    "3.2.3 #19": ([("v", "g*(a + b*x)/(c + d*x)"), ("u", f"h/({_LINES})")], ["g", "h"]),
    "9.3 #26": ([("u", "k*(w*D[v, x] + v*D[w, x])")], ["k"]),
    **dict.fromkeys(("9.3 #27", "9.3 #28"), ([("u", "k*(p*w*D[v, x] + q*v*D[w, x])")], ["k"])),
    **dict.fromkeys(("9.3 #29", "9.3 #30", "9.3 #31", "9.3 #32"),
                    ([("u", "k*(p*w*D[v, x] - q*v*D[w, x])")], ["k"]))}
# RUBI's locals for those constants, as the flattened result has them.
EXPONENTS = set("mnpqrs")  # RUBI's names for exponents: a wildcard so called is a number
_SIMPLIFY = {"Simplify", "FullSimplify"}


def plain(t):
    """t without RUBI's Simplify, which leaves the value unchanged."""
    return rewrite(t, lambda s: s[1] if isinstance(s, list) and s[0] in _SIMPLIFY and len(s) == 2 else s)


def index_of(t) -> set:
    """The summation indices of t."""
    return {s[2][1] for s in walk(t) if isinstance(s, list) and s[0] == "Sum" and len(s) == 3
            and isinstance(s[2], list) and len(s[2]) > 1}


def sets(t) -> list:
    return [s for s in walk(t) if isinstance(s, list) and s[0] == "Set" and len(s) == 3]


class Readings(Shapes):
    def __init__(self, P, constraints, R, x, unsupported, key):
        self.key = key
        self.restated = RESTATED.get(key)
        if self.restated:
            pattern, conditions, result, note = self.restated
            P, R = ["Int", term(pattern), P[2]], term(result)
            constraints = [["FreeQ", ["List"], x]] + [term(c) for c in conditions]
        super().__init__(P, constraints, R, x, unsupported)
        if self.restated:
            self.notes.append("restated: " + note)
            own = {h for t in [P, R, *constraints] for h in heads(t) if len(h) == 1 and h.islower()}
            self.functions |= own
        self.pattern = P  # as RUBI has it: a reading may write a wildcard inside another one's value
        self.differentiated = {n for s in walk(P) if isinstance(s, list) and s[0] == "D" for n in names(s[1])}

    # -------------------------------------------------------------- tools

    def freeq(self) -> set:
        return {n for c in self.cs if isinstance(c, list) and c[0] == "FreeQ" and isinstance(c[1], (str, list))
                and (isinstance(c[1], str) or c[1][0] == "List") for n in names(["List", c[1]])}

    def wildcard(self, v) -> bool:
        if not isinstance(v, str):
            return False
        atoms = {s for s in walk(self.pattern) if isinstance(s, str) and name(s) == v}
        return atoms <= {v + "_", v + "."} and bool(atoms) and v not in self.freeq()

    def parameter(self, wanted: str, *conditions) -> str:
        """A new constant of the pattern; `conditions` are functions of it."""
        v = self.fresh(wanted)
        self.cs.append(["FreeQ", ["List", v], self.x])
        self.cs += [c(v) for c in conditions]
        return v

    def constant(self, wanted: str, of, *conditions) -> list:
        """A constant that depends on the parameters of the terms `of` (of the rule, if they have none);
        of the leading coefficient of `of`, a polynomial, if the rule has no parameters."""
        pattern = names(self.P) - self.functions - {self.x}
        own = [n for n in dict.fromkeys(name(s) for s in walk(of) if isinstance(s, str))
               if n in pattern and not self.function_wildcard(n)]
        own = own or [n for n in dict.fromkeys(name(s) for s in walk(self.P) if isinstance(s, str))
                      if n in pattern and not self.function_wildcard(n)]
        if not own:
            if ["PolyQ", of, self.x] not in self.cs:
                raise ValueError(f"no parameters for a constant: {self.key}")
            own = [["Coeff", of, self.x, ["Expon", of, self.x]]]
        v = self.fresh(wanted)
        self.witnesses.add(v)
        self.cs += [c([v, *own]) for c in conditions]
        return [v, *own]

    def function_wildcard(self, v) -> bool:
        """v is a wildcard that may depend on x: no FreeQ, and no numeric condition on it."""
        if not self.wildcard(v) or v in self.freeq() or v in EXPONENTS:
            return False
        if any(c[0] in ("LinearQ", "QuadraticQ") and v in names(["List", c[1]]) for c in self.cs):
            return True
        numeric = {"IntegerQ", "IntegersQ", "IGtQ", "ILtQ", "GtQ", "LtQ", "GeQ", "LeQ", "FractionQ", "RationalQ"}
        return not any(isinstance(s, list) and s[0] in numeric and v in names(["List", *s[1:]])
                       for c in self.cs for s in walk(c) if not self.binds(s))

    @staticmethod
    def binds(t) -> bool:
        return bool(heads(t) & {"Expon", "Coeff", "D"})

    def moving(self, t) -> bool:
        """t depends on x."""
        def seen(s):
            if isinstance(s, list) and s[0] in ("Expon", "Coeff"):
                return False
            if isinstance(s, list):
                return name(s[0]) in self.functions or any(seen(a) for a in s[1:])
            return isinstance(s, str) and (name(s) == self.x or name(s) in self.functions
                                           or self.function_wildcard(name(s)))
        return seen(t)

    def everywhere(self, f):
        self.P = rewrite(self.P, f)
        self.result(f)

    def note(self, text: str):
        if text not in self.notes:
            self.notes.append(text)

    # -------------------------------------------------------------- before the locals are substituted

    def terms(self):
        """Constructs with one reading wherever they occur."""
        def f(t):
            if isinstance(t, float) and t.is_integer():
                self.note(f"number: RUBI's pattern has the floating-point number {t}, a misprint of {int(t)}; "
                          f"read as {int(t)}.")
                return int(t)
            if not isinstance(t, list):
                return t
            if t[0] in ("EqQ", "NeQ") and len(t) == 2:
                self.note(f"correction: RUBI's {infix(t)} has one argument, and so never holds or fails; it is "
                          "read as a comparison with 0, which RUBI's rule means.")
                return [*t, 0]
            if t[0] in VALUES:
                self.note(f"expansion: RUBI's {t[0]} returns an equal term written differently; it is read as "
                          "the value of the term.")
                return VALUES[t[0]](*t[1:])
            if t[0] == "Block" and len(t) == 3:
                self.note("syntactic: RUBI's Block only sets an option while it computes; read as its body.")
                return t[2]
            if t[0] == "OddQ" and len(t) == 2:
                return ["IntegerQ", ["Multiply", ["Add", t[1], -1], ["Power", 2, -1]]]
            if t[0] == "Factorial" and len(t) == 2:
                self.note("factorial: RUBI's z! is Gamma[z + 1].")
                return ["Gamma", ["Add", t[1], 1]]
            if t[0] in ("IntegerPart", "FractionalPart") and len(t) == 2:
                return ["IntPart" if t[0] == "IntegerPart" else "FracPart", t[1]]
            if t[0] in ("Numer", "Denom") and len(t) == 2:
                return ["Numerator" if t[0] == "Numer" else "Denominator", t[1]]
            return t
        self.everywhere(f)

    def locals_first(self):
        """The forms of With and Module that `flatten` does not know."""
        def f(t):
            if not isinstance(t, list):
                return t
            if t[0] == "Condition" and len(t) == 3:
                own = sets(t[2])  # Not[FalseQ[Set[r, e]]]
                if own:
                    t = [t[0], t[1], replace_sets(t[2])]
                    for s in own:
                        t = ["With", ["List", s], t]
                return t
            if t[0] == "CompoundExpression" and len(t) == 3 and t[1][0] == "Set":
                return ["With", ["List", t[1]], t[2]]
            if t[0] == "ReplaceAll" and isinstance(t[2], list) and t[2][0] == "List":
                out = t[1]
                for r in t[2][1:]:
                    out = replace(out, r[1], r[2])
                self.note("syntactic: RUBI's Module only gives the coefficients other names while it expands "
                          "the integrand; read without it.")
                return out
            if t[0] == "Module" and len(t) == 3:
                inner = {s[1] for s in sets(t[2])} | index_of(t[2])
                used = names(["List", t[2]])
                return [t[0], ["List", *(s for s in t[1][1:] if isinstance(s, list) or (
                    s in used and s not in inner))], t[2]]
            return t

        def replace_sets(t):
            return rewrite(t, lambda s: s[1] if isinstance(s, list) and s[0] == "Set" else s)
        if "IntHide" not in heads(self.R):
            self.R = rewrite(self.R, f)

    def guard_integral(self):
        """4.7.5 #72: With[{w = Int[…]}, … /; CalculusFreeQ[w, x]] only tests an integral."""
        R = self.R
        if not (isinstance(R, list) and R[0] == "With" and len(R[1]) == 2 and isinstance(R[2], list)
                and R[2][0] == "Condition" and R[2][2] == ["CalculusFreeQ", R[1][1][1], self.x]):
            return
        self.R = R[2][1]
        u = ["FunctionOfTrig", "u", self.x]
        half = ["Tan", ["Multiply", u, ["Power", 2, -1]]]
        self.cs.append(["FunctionOfQ", ["Multiply", half, ["Power", ["FreeFactors", half, self.x], -1]], "u",
                        self.x])
        self.note("syntactic: RUBI computes the integral once and takes the rule only if the result has no "
                  "unevaluated integral; read as satisfied. RUBI's SubstFor writes u as a function of "
                  "tan(v/2), v being the linear term.")

    def member_of_x(self):
        if self.key not in MEMBER_OF_X:
            return
        self.cs = [["MemberQ", c[1], "F"] if c[0] == "MemberQ" else c for c in self.cs]
        self.note("correction: RUBI's test is MemberQ[{…}, x], which never holds, since x is the variable of "
                  "integration; read as MemberQ[{…}, F], which the rule means.")

    def integrals_of_sums(self):
        """Sum[Int[f], …], a finite sum, as the integral of the sum."""
        def integrand(t):
            if isinstance(t, list) and t[0] == "Int":
                return t[1]
            if isinstance(t, list) and t[0] == "Add" and all(integrand(a) is not None for a in t[1:]):
                return ["Add", *(integrand(a) for a in t[1:])]
            return None

        def f(t):
            if not (isinstance(t, list) and t[0] == "Sum" and integrand(t[1]) is not None):
                return t
            self.note("sum of integrals: RUBI's finite Sum of integrals is stated as the residual integral of "
                      "the sum, which is the same for a finite sum.")
            return ["Int", ["Sum", integrand(t[1]), t[2]], self.x]
        self.R = rewrite(self.R, f)

    def root_of_quotient(self):
        """r = Numerator[Rt[t, n]] and s = Denominator[Rt[t, n]] inside a sum or for ANY_ROOT, where t is
        a/b or -a/b: b r^n = a s^n or b r^n = -a s^n."""
        if "Sum" not in heads(self.R) and self.key not in ANY_ROOT:
            return
        roots = {repr(t[1]): t[1] for t in walk(self.R) if isinstance(t, list)
                 and t[0] in ("Numerator", "Denominator") and isinstance(t[1], list) and t[1][0] == "Rt"}
        for t in roots.values():
            u, n = t[1], t[2] if len(t) > 2 else 2
            *_, above, (_, below, _) = u
            nonzero, free = ANY_ROOT.get(self.key, "s"), self.key in ANY_CONSTANTS
            # Without the relation, the other one of r and s needs a condition that it has a value.
            other = [lambda c: ["Defined", c]] if free else []
            s, r = (self.constant(v, t, *([lambda c: ["NeQ", c, 0]] if v == nonzero else other)) for v in "sr")
            if not free:
                self.cs.append(["EqQ", ["Multiply", below, ["Power", r, n]],
                                times(*([-1] if self.negative(u) else []), above, ["Power", s, n])])
            self.result(lambda z: r if z == ["Numerator", t] else s if z == ["Denominator", t] else z)
            begin = f"root: RUBI's r and s are the numerator and the denominator of {infix(t)}, as it is written. "
            if free:
                self.note(f"{begin}The formula holds for any two constants r and s (function metavariables of a and b) "
                          f"with {nonzero} ≠ 0. More general than RUBI's rule.")
                continue
            own, which = ("a, b, and n", f"{infix(n)}-th") if n == "n" else ("a and b", ("square", "cube")[n - 2])
            relation = f"{infix(below)} r^{infix(n)} = {infix(times(*([-1] if self.negative(u) else []), above))} s^{infix(n)}"
            self.note(f"{begin}They are stated as constants r and s (function metavariables of {own}) with "
                      f"{nonzero} ≠ 0 and {relation}. More general than RUBI's rule: any {which} root, written as "
                      "any quotient.")

    @staticmethod
    def negative(t) -> bool:
        return isinstance(t, list) and t[0] == "Multiply" and t[1] == -1

    def symbolic_roots(self):
        """Rt[u, n] with an n that is not a number, or for ANY_ROOT: any r with r^n = u."""
        found = {repr(t): t for t in walk(self.R) if isinstance(t, list) and t[0] == "Rt" and len(t) == 3
                 and (self.key in ANY_ROOT or not isinstance(t[2], int))}
        for t in found.values():
            r = self.constant("r", t, *([lambda c: ["NeQ", c, 0]] if ANY_ROOT.get(self.key) else []))
            self.cs.append(["EqQ", ["Power", r, t[2]], t[1]])
            self.result(lambda z: r if z == t else z)
            self.note(f"root: RUBI's {infix(t)} is stated as a constant r (a function metavariable of its "
                      f"parameters) with r^({infix(t[2])}) = {infix(t[1])}. More general than RUBI's rule: "
                      "any such root, not only the principal one.")

    def unit_powers(self):
        """(-1)^z for a z that is not an integer: exp(i Pi z)."""
        def f(t):
            if isinstance(t, list) and t[0] == "Power" and t[1] == -1 and isinstance(t[2], list) \
                    and not self.is_integer_term(t[2]):
                self.note("power of -1: Mathematica's (-1)^z is exp(i Pi z), and is stated so.")
                return ["Power", "E", ["Multiply", "ImaginaryI", "Pi", t[2]]]
            return t
        self.R = rewrite(self.R, f)

    def is_integer_term(self, t) -> bool:
        return isinstance(t, int) or t == ["Multiply", "m", ["Power", 2, -1]] or (
            isinstance(t, str) and any(s[1] == t for c in self.cs for s in walk(c) if isinstance(s, list)
                                       and s[0] in ("IntegerQ", "IGtQ", "ILtQ") and len(s) > 1)) or (
            isinstance(t, list) and t[0] == "IntPart")

    def written_twice(self):
        """If over MatchQ: forms with the same value."""
        def f(t):
            if isinstance(t, list) and t[0] == "If" and len(t) == 4 and isinstance(t[1], list) \
                    and t[1][0] == "MatchQ":
                self.note("forms: RUBI writes the unevaluated integral with cot, coth, or tanh (or sec, sech, "
                          "or csch) if e has the term Pi/2 or f the factor i. The four forms have the same value "
                          "by the identities for a shift by Pi/2 and for i z; the rule is stated with the form "
                          "for all other e and f.")
                return t[3]
            return t
        self.R = rewrite(self.R, f)

    # -------------------------------------------------------------- conditions

    def alternatives(self):
        """If in a condition, and If[FractionQ[n], Denominator[n], 1]."""
        def f(t):
            if isinstance(t, list) and t[0] == "If" and len(t) == 4 and t[1][0] == "RationalQ" \
                    and t[3][0] == "SumSimplerQ":
                self.note(f"condition: RUBI's {infix(t)} is read as {infix(t[2])} for a rational "
                          f"{infix(t[1][1])}; for any other one RUBI's SumSimplerQ only chooses the rule, and "
                          "is read as satisfied. More general than RUBI's rule.")
                return ["Or", ["Not", t[1]], t[2]]
            return t
        self.cs = [rewrite(c, f) for c in self.cs]
        forms = {repr(t): t for t in walk(self.R) if isinstance(t, list) and t[0] == "If"
                 and t[1][0] == "FractionQ" and t[2] == ["Denominator", t[1][1]] and t[3] == 1}
        for t in forms.values():
            n = t[1][1]
            k = self.constant("k", n, lambda c: ["IGtQ", c, 0])
            self.cs.append(["Or", ["Not", ["RationalQ", n]], ["EqQ", k, ["Denominator", n]]])
            self.result(lambda z: k if z == t else z)
            self.note(f"denominator: RUBI's {infix(t)} is the denominator of {n} for a rational {n}, and 1 for "
                      f"any other. It is stated as a positive integer k (a function metavariable of {n}) that is "
                      f"the denominator of {n} if {n} is rational. More general than RUBI's rule for a {n} "
                      "that is not rational: any positive integer.")

    def denominators(self):
        """Denominator[p] where the conditions do not make p rational; Numerator and Denominator of a term."""
        def rational(t):
            return any(isinstance(c, list) and c[0] in ("RationalQ", "FractionQ") and t in c[1:] for c in self.cs)
        found = {repr(t[1]): t[1] for t in walk(["List", self.R, *self.cs]) if isinstance(t, list)
                 and t[0] in ("Numerator", "Denominator") and len(t) == 2 and not rational(t[1])}
        for t in found.values():
            own = plain(t)
            s = self.constant("k" if isinstance(t, str) else "s", own, lambda c: ["NeQ", c, 0])
            if isinstance(t, str):
                self.cs.append(["Or", ["Not", ["RationalQ", t]], ["EqQ", s, "\u0004"]])
                self.note(f"denominator: RUBI's Denominator[{t}] is the denominator of {t} for a rational {t}, and "
                          f"for any other one it depends on how {t} is written. It is stated as a constant "
                          f"{s[0]} ≠ 0 (a function metavariable of {t}) that is the denominator of {t} if {t} is "
                          f"rational. More general than RUBI's rule for a {t} that is not rational.")
            else:
                self.note(f"quotient: RUBI's Numerator and Denominator of {infix(own)} depend on how that term "
                          f"is written; it is their quotient. The denominator is stated as a constant "
                          f"{s[0]} ≠ 0 (a function metavariable of the term's parameters), and the numerator as "
                          "the product of it and the term. More general than RUBI's rule: it covers every way "
                          "to write the quotient.")
            self.result(lambda z: s if z == ["Denominator", t] else times(s, own) if z == ["Numerator", t]
                        else ["Denominator", t] if z == "\u0004" else z)

    def missing_freeq(self):
        v = NOT_FREE.get(self.key)
        if v:
            self.cs.append(["FreeQ", ["List", v], self.x])
            self.note(f"correction: RUBI's rule has no FreeQ test for {v} and also matches with a {v} that "
                      f"depends on x, for which it is wrong; so the statement has the condition that {v} is "
                      "free of x.")

    def stray_factor(self):
        if self.key in STRAY_FACTOR:
            self.R = rewrite(self.R, lambda t: 1 if t == "u" else t)
            self.note("correction: the residual integrand of RUBI's rule has the factor u, which its pattern "
                      "does not bind, so RUBI's result contains the symbol u; stated without it.")

    def misprint(self):
        """8.1 #69: the condition for g + h x to be a multiple of d + e x."""
        if self.key == "8.1 #69":
            c = next(c for c in self.cs if c[0] == "EqQ")
            self.cs[self.cs.index(c)] = term("EqQ[e*g - d*h, 0]")
            self.cs.append(["FreeQ", ["List", "h"], self.x])
            self.note(f"correction: RUBI's rule has {infix(c)} and no FreeQ test for h, and its result does not "
                      "contain h. The result is right where g + h x is a multiple of d + e x, that is, where "
                      "e g - d h = 0; stated with that condition and with h free of x.")

    def two_forms(self):
        """9.1 #7: Not[RationalQ[p]] and RationalQ[Simplify[p]]."""
        for c in list(self.cs):
            if c[0] == "RationalQ" and isinstance(c[1], list) and c[1][0] == "Simplify" \
                    and ["Not", ["RationalQ", c[1][1]]] in self.cs:
                p = c[1][1]
                self.cs.remove(["Not", ["RationalQ", p]])
                self.note(f"syntactic: RUBI's Not[RationalQ[{p}]] and RationalQ[Simplify[{p}]] say that {p} is a "
                          "rational number that is not yet written as one; stated as RationalQ on values.")

    def common_factor(self):
        """1.3.3 #19, #20: Rx = PolyGCD[Px, Qx, x]."""
        gcds = [t for t in walk(self.R) if isinstance(t, list) and t[0] == "PolyGCD"]
        if not gcds:
            return
        _, p, q, x = g = gcds[0]
        r, a, b = self.fresh("R"), self.fresh("A"), self.fresh("B")
        self.functions |= {r, a, b}
        self.cs = [c for c in self.cs if c not in (["NeQ", g, 1], ["PolyQ", p, x], ["PolyQ", q, x])]
        self.R = rewrite(self.R, lambda t: [a, x] if t == ["PolynomialQuotient", p, g, x]
                         else [b, x] if t == ["PolynomialQuotient", q, g, x] else [r, x] if t == g else t)
        self.bind(p, ["Multiply", [r, x], [a, x]])
        self.bind(q, ["Multiply", [r, x], [b, x]])
        self.cs += [["PolyQ", [f, x], x] for f in (r, a, b)]
        self.note(f"common factor: RUBI's Rx is the greatest common divisor of the polynomials {p} and {q}. They "
                  f"are stated as {p} = {r} {a} and {q} = {r} {b}, {r}, {a}, and {b} being function metavariables "
                  "with the condition rubi1#PolyQ. More general than RUBI's rule: any common factor.")

    def rational_root(self):
        """1.3.2 #4, #5: S = Root[cubic, 3] with RationalQ[S]."""
        for t in [t for t in walk(self.R) if isinstance(t, list) and t[0] == "Root"][:1]:
            s = self.constant("S", t[1])
            self.result(lambda z: s if z == t else z)
            self.cs.append(["EqQ", replace(t[1], self.x, s), 0])
            self.note("root of a cubic: RUBI's S is one root (by Mathematica's order) of a cubic polynomial, and "
                      "the rule asks that it is rational. It is stated as a rational constant S (a function "
                      "metavariable of the coefficients) at which the cubic is 0. More general than RUBI's rule: "
                      "any rational root.")

    def lowest_power(self):
        """r = Expon[P, x, Min]: P = x^r Q."""
        found = {repr(t): t for t in walk(["List", self.R, *self.cs]) if isinstance(t, list) and t[0] == "Expon"
                 and len(t) == 4 and t[3] == "Min"}
        for t in found.values():
            p = t[1]
            r = self.parameter("r", lambda v: ["IGtQ", v, 0])
            power = ["Power", self.x, r]
            self.result(lambda z: r if z == t else z)
            self.cs = [c for c in self.cs if c not in (["IGtQ", r, 0], ["GtQ", r, 0])] + [["IGtQ", r, 0]]
            self.result(lambda z: p if z == ["Multiply", p, ["Power", power, -1]] else z)
            keep, self.cs = self.cs, []
            stated = self.R
            self.bind(p, "\u0005")
            self.R, self.cs = stated, keep
            self.P = replace(self.P, "\u0005", ["Multiply", power, p + "_"])
            self.note(f"lowest power: RUBI's r is the lowest exponent of the polynomial {p}. {p} is stated as "
                      f"x^r {p}, with a polynomial {p} and an integer r > 0. More general than RUBI's rule: any "
                      "power of x that divides the polynomial.")

    # -------------------------------------------------------------- functions of x

    def bound_wildcards(self):
        """EqQ[v, y] between wildcards: v is y."""
        for c in list(self.cs):
            if c[0] == "EqQ" and len(c) == 3 and all(isinstance(a, str) and self.function_wildcard(a)
                                                     for a in c[1:]) and c[1] != c[2]:
                self.cs.remove(c)
                self.bind(c[1], c[2])
                self.cs = [[d[0], ["List", *dict.fromkeys(d[1][1:])], *d[2:]] if d[0] in (
                    "LinearQ", "QuadraticQ") and isinstance(d[1], list) and d[1][0] == "List" else d
                    for d in self.cs]
                self.note(f"equal terms: RUBI's {infix(c)} says that the two terms are equal; {c[1]} is stated as "
                          f"{c[2]}.")

    def polylog_argument(self):
        """5.3.4 #117–124, 7.3.1 #137–144: EqQ[u^2 - g^2, 0] and a result with PolyLog of u."""
        if "PolyLog" in heads(self.R) and any(c[0] == "EqQ" and c[2] == 0 and "u" in names(["List", c[1]])
                                              for c in self.cs) and self.function_wildcard("u"):
            self.cs.append(["DifferentiableQ", "u"])
            self.note("derivative: the result has PolyLog of u, whose derivative needs that of u; the statement "
                      "has the condition that u is differentiable where it is defined "
                      "(osr1#differentiable). RUBI leaves it to the terms that can occur as u.")

    def constant_difference(self):
        """FreeQ[v - w, x]: v = w + k."""
        for c in list(self.cs):
            if c[0] == "FreeQ" and isinstance(c[1], list) and c[1][0] == "Add" and len(c[1]) == 3 \
                    and isinstance(c[1][1], str) and c[1][2] == ["Multiply", -1, c[1][2][2]]:
                v, w = c[1][1], c[1][2][2]
                self.cs = [d for d in self.cs if d not in (c, ["NeQ", w, v], ["NeQ", v, w])]
                k = self.parameter("k", lambda z: ["NeQ", z, 0])
                self.result(lambda z: k if z == c[1] else z)
                self.bind(v, ["Add", w, k])
                self.note(f"constant difference: RUBI's {infix(c)} and NeQ[{w}, {v}] say that {v} is {w} and a "
                          f"constant that is not 0; {v} is stated as {w} + {k}, with a new parameter {k} ≠ 0.")

    def constants(self):
        """The rules of CONSTANTS: a constant that With computes and FreeQ tests."""
        if self.key not in CONSTANTS:
            return
        bound, constants = CONSTANTS[self.key]
        locals_ = {n: e for n, e in ((s[1], s[2]) for s in sets(self.R))}
        old = {}
        for wanted, (local, e) in zip(constants, locals_.items()):
            old[local] = self.fresh(wanted) if wanted in names(self.P) else wanted
            self.used.add(old[local])
        test = next(t[2] for t in walk(self.R) if isinstance(t, list) and t[0] == "Condition")
        if test[0] != "FreeQ":
            raise ValueError(f"CONSTANTS: {self.key}")
        body = next(t[1] for t in walk(self.R) if isinstance(t, list) and t[0] == "Condition")
        self.R = rewrite(body, lambda t: old.get(t, t) if isinstance(t, str) else t)
        new = dict(zip(constants, old.values()))
        for v, text in bound:
            self.bind(v, rewrite(term(text), lambda t: new.get(t, t) if isinstance(t, str) else t))
        ks = list(new.values())
        self.cs += [["FreeQ", ["List", *ks], self.x], *(["NeQ", k, 0] for k in ks)]
        self.note("constant quotient: RUBI computes " + " and ".join(
            f"{n} = {infix(plain(e))}" for n, e in locals_.items()) + " and asks that it is free of x. "
            + " and ".join(f"{v} is stated as {infix(rewrite(term(s), lambda t: new.get(t, t) if isinstance(t, str) else t))}"
                           for v, s in bound) + f", with {' and '.join(ks)} ≠ 0 as new "
            f"parameter{'s' if len(ks) > 1 else ''} (RUBI's pattern does not match with 0). As general as RUBI's "
            "rule where both sides are defined.")

    def derivative_divides(self):
        """q = DerivativeDivides[y, u, x]: u = q y'."""
        inert = lambda t: t[1] if isinstance(t, list) and t[0] == "ActivateTrig" else t  # noqa: E731
        if "DerivativeDivides" not in heads(self.R):
            return
        self.R = rewrite(self.R, inert)
        self.cs = [rewrite(c, inert) for c in self.cs]
        found = {repr(t): t for t in walk(self.R) if isinstance(t, list) and t[0] == "DerivativeDivides"}
        t = next(iter(found.values()))
        parts = t[2][1:] if isinstance(t[2], list) and t[2][0] == "Multiply" else [t[2]]
        w = next((a for a in parts if self.function_wildcard(a)), None)
        if w is None or len(found) != 1:
            self.fail("DerivativeDivides", "DerivativeDivides of a term without a wildcard")
        q = self.parameter("q", lambda v: ["NeQ", v, 0])
        self.result(lambda z: q if z == t else z)
        self.cs = [c for c in self.cs if c != ["Not", ["FalseQ", q]]]
        value = times(q, ["D", t[1], self.x], *(["Power", a, -1] for a in parts if a != w))
        self.bind(w, value)
        self.note(f"derivative: RUBI's {infix(t)} is the constant q with {infix(t[2])} = q D[{infix(t[1])}, x], if "
                  f"there is one. {w} is stated as {infix(value)}, with q ≠ 0 as a new parameter. As general as "
                  "RUBI's test, which finds only some of these constants.")

    def divides(self):
        """r = Divides[y^m, v^m, x]: v^m = r y^m."""
        for t in [t for t in walk(self.R) if isinstance(t, list) and t[0] == "Divides"][:1]:
            r = self.parameter("r", lambda v: ["NeQ", v, 0])
            self.result(lambda z: r if z == t else z)
            self.cs = [c for c in self.cs if c != ["Not", ["FalseQ", r]]]
            v, m = t[2][1], t[2][2]
            self.P = rewrite(self.P, lambda z: ["Multiply", r, t[1]] if isinstance(z, list) and z[0] == "Power"
                             and name(str(z[1])) == v and name(str(z[2])) == m else z)
            self.note(f"constant quotient: RUBI's {infix(t)} is the constant r with {infix(t[2])} = r {infix(t[1])}; "
                      f"{infix(t[2])} is stated so, with r ≠ 0 as a new parameter.")

    def named_functions(self):
        """Wildcards that stand for a function: F_ with a test of its name."""
        hs = {h for h in heads(self.P) if h.endswith("_")}
        if not hs:
            return
        own = {name(h): h for h in hs}
        fixed, any_function = {}, {}
        for c in list(self.cs):
            tests = [d for d in (c[1:] if c[0] == "Or" else [c]) if isinstance(d, list)]
            f = next((s for d in tests for s in d[1:] if isinstance(s, str) and s in own), None)
            if f is None or c[0] == "FreeQ":
                continue
            values = [d[2] for d in tests if d[0] == "EqQ"]
            if c[0] == "Or" and len({v.lower() for v in values}) == 1 and len(values) == len(tests):
                fixed[f] = next(v for v in values if v[0].isupper())
            elif c[0] in ("TrigQ", "HyperbolicQ", "InertTrigQ", "MemberQ", "Or"):
                any_function[f] = c
            else:
                self.fail(c[0], f"the test {infix(c)} on a function")
            self.cs.remove(c)
        for f in own:
            if f not in fixed:
                any_function.setdefault(f, None)
        self.cs = [["FreeQ", ["List", *(v for v in c[1][1:] if v not in own)], c[2]]
                   if c[0] == "FreeQ" and isinstance(c[1], list) and c[1][0] == "List" else c for c in self.cs]

        def f(t):
            if not (isinstance(t, list) and isinstance(t[0], str) and name(t[0]) in own):
                return t
            return [fixed.get(name(t[0]), name(t[0])), *t[1:]]
        self.everywhere(f)
        self.functions |= set(any_function)
        for v, g in fixed.items():
            self.note(f"function: RUBI's {v} is {g} (or its inert copy); stated with {g}.")
        for v, c in any_function.items():
            self.note(f"function: RUBI's {v} stands for " + (f"a function with {infix(c)}" if c else "any function")
                      + f"; it is stated as a function metavariable {v}"
                      + (", for every function. More general than RUBI's rule, whose identity does not depend on "
                         "the function. A counterexample refutes the rule as RUBI applies it only if its function "
                         "passes RUBI's test." if c else "."))

    def rational_functions(self):
        for c in list(self.cs):
            if c[0] != "RationalFunctionQ" or len(c) != 3:
                continue
            self.cs.remove(c)
            if c[1] == ["Multiply", ["D", "u", self.x], ["Power", "u", -1]]:
                self.cs.append(["DifferentiableQ", "u"])
                self.note("derivative: RUBI asks that D[u, x]/u is a rational function. The identity needs only "
                          "that u is differentiable where it is defined (osr1#differentiable), and is stated so. "
                          "More general than RUBI's rule.")
                continue
            if not self.wildcard(c[1]):
                self.fail("RationalFunctionQ", "RationalFunctionQ of a term that is not a wildcard")
            p, q = self.fresh("P"), self.fresh("Q")
            self.functions |= {p, q}
            self.bind(c[1], ["Multiply", [p, self.x], ["Power", [q, self.x], -1]])
            self.cs += [["PolyQ", [p, self.x], self.x], ["PolyQ", [q, self.x], self.x]]
            self.note(f"rational function: RUBI's {infix(c)} says that {c[1]} is a quotient of two polynomials; it is "
                      f"stated as {p}[x]/{q}[x], {p} and {q} being function metavariables with the condition "
                      "rubi1#PolyQ. As general as RUBI's test.")

    def derived_factor(self):
        """2.3 #105: z = v y/(Log[F] D[u, x]) and D[z, x] = w y."""
        if self.key != "2.3 #105":
            return
        c = next(c for c in self.cs if c[0] == "EqQ")
        self.cs.remove(c)
        z = c[1]
        self.bind("w", ["Multiply", z, ["Power", "y", -1]])
        self.note(f"derivative: RUBI asks that {infix(plain(c))}; w is stated as the left side divided by y. As "
                  "general as RUBI's rule where y is not 0.")

    def proportional(self, a, b, degree: int) -> list:
        """a/b is free of x, for two polynomials of this degree."""
        def coefficient(t, k):
            if isinstance(t, str):
                return ["Coefficient", t, self.x, k]
            if t[0] != "Add" or len(t) != 3 or t[2][0] != "Multiply" or t[2][2] != self.x:
                self.fail("EqQ", "a quotient of terms that are not linear")
            return t[1] if k == 0 else t[2][1]
        return [["EqQ", ["Multiply", coefficient(a, i), coefficient(b, j)],
                 ["Multiply", coefficient(a, j), coefficient(b, i)]]
                for i in range(degree) for j in range(i + 1, degree + 1)]

    def linear_pairs(self):
        for c in list(self.cs):
            if c[0] == "LinearPairQ":
                _, u, v, x = c
                self.cs.remove(c)
                self.cs += [["LinearQ", ["List", u, v], x], *self.proportional(u, v, 1)]
                self.note(f"proportional terms: RUBI's {infix(c)} says that {u} and {v} are linear and that their "
                          f"quotient is free of x; stated as {u}0 {v}1 = {u}1 {v}0 for their coefficients.")
            elif c[0] == "EqQ" and c[2] == 0 and isinstance(d := plain(c[1]), list) and d[0] == "D" \
                    and isinstance(d[1], list) and d[1][0] == "Multiply" and len(d[1]) == 3 \
                    and isinstance(d[1][2], list) and d[1][2][0] == "Power" and d[1][2][2] == -1:
                a, b, x = d[1][1], d[1][2][1], d[2]
                self.cs.remove(c)
                self.cs += self.proportional(a, b, 2 if any(d[0] == "QuadraticQ" for d in self.cs) else 1)
                self.note(f"proportional terms: RUBI's {infix(plain(c))} says that the quotient is free of x; stated "
                          "for the coefficients: those of the one term are proportional to those of the other.")

    def piecewise_linear(self):
        if not any(c[0] == "PiecewiseLinearQ" for c in self.cs):
            return
        self.R, self.cs = plain(self.R), [plain(c) for c in self.cs]
        out = []
        for c in self.cs:
            if c[0] == "PiecewiseLinearQ":
                out += [[c[0], u, c[-1]] for u in c[1:-1]]
                self.note(f"piecewise linear: RUBI's {infix(c)} says that the derivative is free of x, as for "
                          "ArcTanh[Tanh[a + b x]]. It is stated as osr1#piecewiseLinear: one constant, not 0, is the "
                          "derivative wherever the term is defined nearby. As general as RUBI's test, whose "
                          "terms contain x.")
            elif c[0] == "NeQ" and c[2] == 0 and self.moving(c[1]):
                a, b = c[1][1], ["Multiply", *c[1][2][2:]]
                out.append(["ApartQ", a, b])
                self.note(f"correction: RUBI's {infix(c)} asks that the difference, which is piecewise "
                          "constant, is not 0 as a term. RUBI's result divides by it and is wrong on an interval "
                          "where it is 0 (as for ArcTanh[Tanh[x]] and x); so the statement asks that the two "
                          "terms differ wherever they are defined (osr1#apart).")
            elif c[0] in ("PosQ", "NegQ") and self.moving(c[1]):
                out.append(["AboveQ", *((c[1], 0) if c[0] == "PosQ" else (0, c[1]))])
                self.note(f"sign: RUBI's {infix(c)} on a term that is piecewise constant is stated as the sign of "
                          "its value wherever it is defined (osr1#above).")
            elif c[0] == "GtQ" and any(self.moving(t) for t in c[1:]):  # from data/condition-ranges.tsv
                out.append(["StatedAboveQ", *c[1:]])  # the condition is chosen: no undecided test
                self.note(f"sign: {infix(c)} for a term that is piecewise constant is stated as the sign of its value "
                          "wherever it is defined (osr1#above).")
            else:
                out.append(c)
        self.cs = out

    def quotient_of_linears(self):
        for c in list(self.cs):
            if c[0] != "QuotientOfLinearsQ":
                continue
            u = c[1]
            self.cs.remove(c)
            ps = [self.parameter(f"{u}{i}") for i in range(4)]
            parts = ["QuotientOfLinearsParts", u, self.x]
            self.result(lambda t: ps[t[2] - 1] if isinstance(t, list) and t[0] == "Part" and t[1] == parts else t)
            value = ["Multiply", ["Add", ps[0], ["Multiply", ps[1], self.x]],
                     ["Power", ["Add", ps[2], ["Multiply", ps[3], self.x]], -1]]
            self.bind(u, value)
            self.note(f"quotient: RUBI's {infix(c)} says that {u} is a quotient of two linear terms; it is stated as "
                      f"{infix(value)} with new parameters. More general than RUBI's test.")

    # -------------------------------------------------------------- polynomials with a negative power

    def generalized_remainder(self):
        """PolynomialQuotient and PolynomialRemainder of x^m P with m < 0."""
        def negative(t):
            """t has a factor with a negative integer exponent."""
            return isinstance(t, list) and t[0] == "Multiply" and any(
                isinstance(a, list) and a[0] == "Power" and isinstance(a[2], str) and any(
                    c[0] == "ILtQ" and a[2] in names(["List", c[1]]) for c in self.cs)
                for a in t[1:])
        found = {repr(t): t for t in walk(self.R) if isinstance(t, list) and t[0] == "PolynomialRemainder"
                 and negative(t[1])}
        if not found:
            return
        if len(found) != 1:
            self.fail("PolynomialRemainder", "two different remainders")
        t, x = next(iter(found.values())), self.x
        used = sorted({s[3] for s in walk(self.R) if isinstance(s, list) and s[0] == "Coeff" and s[1] == t
                       and isinstance(s[3], int)})
        if used:
            cs = {k: self.constant(n, self.P) for k, n in zip(used, ("e", "f"))}
            self.R = rewrite(self.R, lambda s: cs[s[3]] if isinstance(s, list) and s[0] == "Coeff"
                             and s[1] == t else s)
            rest = ["Add", *(times(c, *([["Power", x, k] if k > 1 else x] if k else [])) for k, c in cs.items())]
            what = f"{infix(rest)} with any constants {' and '.join(c[0] for c in cs.values())}"
        else:
            r = self.fresh("S")
            self.functions.add(r)
            rest = [r, x]
            degree = t[2][-1][-1][-1] if t[2][0] == "Add" else 1
            self.cs += [["PolyQ", rest, x], ["LtQ", ["Expon", rest, x], degree]]
            self.R = replace(self.R, t, rest)
            what = f"any polynomial {r} of a degree less than {infix(degree)}"
        self.R = rewrite(self.R, lambda s: ["Multiply", ["Add", s[1], ["Multiply", -1, rest]], ["Power", s[2], -1]]
                         if isinstance(s, list) and s[0] == "PolynomialQuotient" and s[1:] == t[1:] else s)
        self.note(f"remainder: {infix(t[1])} is not a polynomial, and Mathematica's PolynomialRemainder[E, M, x] and "
                  f"PolynomialQuotient[E, M, x] of it are a polynomial S and (E - S)/M. S is stated as {what}, and "
                  "the quotient as (E - S)/M. More general than RUBI's rule, whose S is the one that leaves no "
                  "factor of M in the denominator; the identity holds for all of them.")

    # -------------------------------------------------------------- integers

    def integers(self):
        """Floor, Mod, and Log[2, nn/n] of parameters."""
        def f(t):
            if isinstance(t, list) and t[0] == "Floor" and len(t) == 2:
                if repr(t) not in seen:
                    seen[repr(t)] = self.constant("k", t, lambda c: ["IntegerQ", c])
                    self.note(f"integer: RUBI's {infix(t)} is an integer; it is stated as any integer (a function "
                              "metavariable of its parameters). More general than RUBI's rule, whose identity "
                              "does not depend on the integer.")
                return seen[repr(t)]
            if isinstance(t, list) and t[0] == "Mod" and isinstance(t[2], str):
                if repr(t) not in seen:
                    m, n = t[1:]
                    seen[repr(t)] = self.constant(
                        "r", t, lambda c: ["IntegerQ", c], lambda c: ["GeQ", c, 0], lambda c: ["LtQ", c, n],
                        lambda c: ["IntegerQ", ["Multiply", ["Add", m, ["Multiply", -1, c]], ["Power", n, -1]]])
                    self.note(f"remainder: RUBI's {infix(t)} is stated as the integer r (a function metavariable of "
                              f"{m} and {n}) with 0 ≤ r < {n} and ({m} - r)/{n} an integer.")
                return seen[repr(t)]
            return t
        seen: dict[str, list] = {}
        self.R = rewrite(self.R, f)
        for c in list(self.cs):
            if c[0] == "IGtQ" and isinstance(c[1], list) and c[1][:2] == ["Log", 2] and c[2] == 0:
                self.cs.remove(c)
                j = self.constant("j", c[1], lambda v: ["IGtQ", v, 0])
                self.cs.append(["EqQ", "nn", ["Multiply", ["Power", 2, j], "n"]])
                self.note(f"power of 2: RUBI's {infix(c)} says that nn is 2^j n with an integer j > 0; stated so, j "
                          "being a function metavariable of n and nn.")

    # -------------------------------------------------------------- substitution for a power of x

    def other_variable(self):
        def f(t):
            if not (isinstance(t, list) and t[0] == "Subst" and isinstance(t[2], list) and t[2][0] == "Power"
                    and t[2][1] == self.x and isinstance(t[1], list) and t[1][0] == "Int"):
                return t
            h, e, g = t[1][1], t[2][2], t[3]
            if isinstance(e, list) and e[0] == "Power" and e[2] == -1 or (
                    isinstance(e, list) and e[:2] == ["Multiply", 1]):
                k = e[1] if e[0] == "Power" else e[2][1]
                inner = replace(h, self.x, ["Power", self.x, k])
                self.note(f"substitution: RUBI's Subst[∫H dx, {infix(t[2])}, g] writes the integral with "
                          f"z = {infix(t[2])} and puts g for z. With x = z^k it is stated as Subst[∫k z^(k - 1) "
                          "H(z^k) dz, z, g].")
                return ["Subst", ["Int", ["Multiply", k, ["Power", self.x, ["Add", k, -1]], inner], self.x],
                        self.x, g]
            y = ["Power", g, ["Power", e, -1]]
            front = ["Multiply", self.x, *(a for a in h[1:] if isinstance(a, list) and a[0] == "Power"
                                           and a[1] == ["Multiply", "d", self.x])] \
                if h[0] == "Multiply" else self.x
            self.note(f"substitution: RUBI's Subst[∫H dx, {infix(t[2])}, g] puts g for {infix(t[2])} in the integral "
                      f"and leaves the other x. The integral has the form p(x) G({infix(t[2])}) with "
                      f"p(x) = {infix(front)}; so the result is stated as p(x)/p(y) Φ(y) with y = g^(1/({infix(e)})), "
                      "Φ being the residual integral.")
            return ["Multiply", front, ["Power", replace(front, self.x, y), -1], ["Subst", t[1], self.x, y]]
        self.R = rewrite(self.R, f)

    # -------------------------------------------------------------- substitution in a wildcard

    def substituted_wildcards(self):
        """ReplaceAll[u, x -> t] and SubstPower[u, x, k] of a wildcard u: u as a function, at t."""
        found = set()

        def f(t):
            if isinstance(t, list) and t[0] == "SubstPower" and len(t) == 4:
                found.add(t[1])
                return [t[1], ["Power", self.x, t[3]]]
            if isinstance(t, list) and t[0] == "ReplaceAll" and isinstance(t[1], str) \
                    and isinstance(t[2], list) and t[2][:2] == ["Rule", self.x] and self.function_wildcard(t[1]) \
                    and not any(c[0] == "PolyQ" and c[1] == t[1] for c in self.cs):
                found.add(t[1])
                return [t[1], t[2][2]]
            return t
        self.R = rewrite(self.R, f)
        self.functions |= found
        for u in sorted(found):
            self.note(f"substitution: RUBI puts a term for x in {u}; {u} is stated as a function metavariable, "
                      "applied to that term.")

    # -------------------------------------------------------------- tests and constants

    def content(self):
        """RemoveContent[t, x]: t without its constant factor."""
        found = {repr(t): t for t in walk(self.R) if isinstance(t, list) and t[0] == "RemoveContent"}
        for t in found.values():
            k = self.constant("k", t[1], lambda c: ["NeQ", c, 0])
            self.result(lambda z: ["Multiply", k, t[1]] if z == t else z)
            of = "a function metavariable of the " + (
                "parameters" if isinstance(k[1], str) else "leading coefficient of the term")
            self.note(f"constant factor: RUBI's RemoveContent[{infix(t[1])}, x] is the term divided by a constant "
                      f"factor, which depends on how it is written. It is stated as {k[0]} times the term, {k[0]} "
                      f"being any constant other than 0 ({of}). More general "
                      "than RUBI's rule; the factor does not change the derivative of the logarithm. A "
                      "counterexample refutes the rule as RUBI applies it only if its constant is RUBI's.")

    def absolute(self):
        def f(t):
            if isinstance(t, list) and t[0] == "Sign" and len(t) == 2:
                self.note(f"sign: RUBI's {infix(t)} is stated as {infix(t[1])}/|{infix(t[1])}|.")
                return ["Multiply", t[1], ["Power", ["Abs", t[1]], -1]]
            return t
        self.R = rewrite(self.R, f)

    def tests(self):
        """Conditions that only choose the rule."""
        bound = names(self.P) | self.functions | {f[0] for f in self.witness_terms()} | self.freeq()
        dropped = []

        def test(c) -> bool:
            if not isinstance(c, list):
                return False
            if c[0] in TESTS or c[0] == "RationalFunctionQ":
                return True
            if c[0] in ("NeQ", "RationalQ") and any(self.moving(a) for a in c[1:]):
                return True
            unbound = {n for n in names(c) if n and n[0].isalpha() and n[0].islower()} - bound - {self.x}
            if unbound and not heads(c) & {"Coeff", "Expon"}:
                return True
            return False

        def relax(c, negative=False):
            if not isinstance(c, list):
                return c
            if test(c):
                return "True"
            if c[0] == "Not":
                inner = c[1]
                if any(test(s) or isinstance(s, list) and s[0] in ("FreeQ", *DROPPED_NEGATIVE, *DROPPED)
                       or isinstance(s, list) and s[0] == "EqQ" and any(self.moving(a) for a in s[1:])
                       for s in walk(inner)):
                    return "True"
                return c
            if c[0] == "And":
                rest = [r for r in map(relax, c[1:]) if r != "True"]
                return "True" if not rest else rest[0] if len(rest) == 1 else ["And", *rest]
            if c[0] == "Or":
                arms = [relax(a) for a in c[1:]]
                if "True" in arms or any(isinstance(a, list) and a[0] == "FreeQ" for a in arms):
                    return "True"
                return ["Or", *arms]
            return c
        out = []
        for c in self.cs:
            if c[0] in ("FreeQ", "PolyQ", "DifferentiableQ", "AgreeQ", "ApartQ", "AboveQ", "StatedAboveQ",
                        "PiecewiseLinearQ"):
                out.append(c)
                continue
            r = relax(c)
            if r != c:
                dropped.append(c)
            if r != "True":
                out.append(r)
        self.cs = out
        if dropped:
            one = len(dropped) == 1
            it = "it" if one else "them"
            self.note(
                f"syntactic: RUBI's {'; '.join(infix(c) for c in dropped)} only {'chooses' if one else 'choose'} "
                f"this rule over others, and the identity does not rely on {it}; the tests of form in {it} are "
                "read as satisfied. More general than RUBI's rule: a counterexample refutes the rule as RUBI "
                f"applies it only if it also passes {it}.")

    def witness_terms(self) -> list:
        return [t for t in walk(["List", self.R, *self.cs]) if isinstance(t, list) and t[0] in self.witnesses]

    def polynomial_functions(self):
        """PolynomialQ as PolyQ."""
        self.cs = [["PolyQ", *c[1:]] if c[0] == "PolynomialQ" else c for c in self.cs]

    def derivative_in_result(self):
        """D[u, x] in the result of a function u that the pattern does not differentiate."""
        polys = {name(str(c[1] if isinstance(c[1], str) else c[1][0])) for c in self.cs if c[0] == "PolyQ"}
        seen = {n for s in walk(["List", self.P, self.R]) if isinstance(s, list) and s[0] == "D"
                for n in names(["List", s[1]])}
        for v in sorted(seen - polys - self.differentiated - {self.x}):
            if not (self.function_wildcard(v) or v in self.functions):
                continue
            tests = names(["List", *(c for c in self.cs if c[0] in ("DifferentiableQ", "PiecewiseLinearQ",
                                                                    "LinearQ", "QuadraticQ"))])
            in_pattern = {n for s in walk(self.P) if isinstance(s, list) and s[0] == "D" for n in names(["List", s[1]])}
            if v in tests or v in in_pattern:
                continue
            self.cs.append(["DifferentiableQ", v if v not in self.functions else [v, self.x]])
            self.note(f"derivative: the result has the derivative of {v}; the statement has the condition that {v} "
                      "is differentiable where it is defined (osr1#differentiable), which RUBI leaves to the "
                      "terms that can occur.")

    def earlier(self):
        if self.key in EARLIER and self.tests_kept:
            c, why = EARLIER[self.key]
            self.cs.append(term(c))
            self.note(why)

    def weaker(self):
        """4.3.1.2 #11: an Or of five cases, 67 clauses as a conjunctive normal form."""
        if self.key == "4.3.1.2 #11":
            c = next(c for c in self.cs if c[0] == "Or")
            self.cs[self.cs.index(c)] = ["LtQ", "m", 0]
            self.note(f"condition: RUBI's {infix(c)} is an alternative of five cases, in each of which m < 0; it is "
                      "stated as m < 0. More general than RUBI's rule: a counterexample refutes the rule as RUBI "
                      "applies it only if it also passes RUBI's condition.")

    def positive_index(self):
        if self.key in ("4.1.7 #44*", "4.1.7 #18"):
            self.cs.append(["GtQ", "n", 0])
            self.note("condition: RUBI's rule asks only that n/2 is an integer. A negative n does not occur (a "
                      "negative power of sin is a power of csc, which other rules take), and the sum is empty "
                      "for it; so the statement has the condition n > 0.")

    def run(self) -> "Readings":
        first = (self.terms, self.unevaluated, self.guard_integral, self.member_of_x, self.constants, self.locals_first,
                 self.flatten, self.positive_index, self.weaker, self.earlier, self.integrals_of_sums, self.root_of_quotient,
                 self.symbolic_roots, self.unit_powers, self.written_twice, self.alternatives, self.missing_freeq,
                 self.stray_factor, self.misprint, self.two_forms, self.common_factor, self.rational_root, self.lowest_power,
                 self.divides, self.derivative_divides, self.bound_wildcards, self.polylog_argument,
                 self.constant_difference, self.named_functions, self.piecewise_linear, self.rational_functions,
                 self.derived_factor, self.linear_pairs, self.quotient_of_linears, self.generalized_remainder, self.integers,
                 self.denominators, self.other_variable, self.polynomial_functions, self.substituted_wildcards,
                 self.content, self.absolute, self.tests)
        for step in first:
            step()
        for step in (self.derivatives, self.linear_argument, self.function_of, self.polynomials,
                     self.subst_for_power, self.binomials, self.replace_all, self.drop, self.free_factors,
                     self.sums, self.helpers, self.derivative_in_result):
            step()
        return self


def key(legacy: str) -> str:
    """'1.4.1 #68' for a rule of the converted list, '1.1.1.1 #10*' for one of the pinned release."""
    release = legacy.startswith("rubi@")
    path, _, n = legacy.split(":", 1)[1].rpartition(":")
    section = path.split("/")[-1].removesuffix(".m")
    number = section.split(" ")[0] + ("d" if section.startswith("9.2 Derivative") else "")
    return f"{number} #{n}" + "*" * release


def apply(P, constraints, R, x, unsupported, legacy, tests: bool = True) -> Readings:
    """With `tests` false, the condition that an earlier rule leaves to this one is left out."""
    readings = Readings(P, constraints, R, x, unsupported, key(legacy))
    readings.tests_kept = tests
    return readings.run()
