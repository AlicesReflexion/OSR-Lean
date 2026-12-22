"""Rubi's structural tests, stated as the mathematical property a rule relies on.

`scripts/state_rubi_rules.py` calls `apply` for the rules it cannot state otherwise.  `apply`
rewrites a rule (parsed FullForm terms) into one without the structural tests below, and records
one finding for each reading (docs/fork-changes.md, "Structural tests"):

* `FreeFactors[v, x]` is a constant c with v = c w.  It becomes a constant c, free of x, with the
  condition c != 0; `NonfreeFactors[v, x]` is v / c.
* `PolyQ[P, x^n]`: P is a polynomial in x^n.  P is written p(x^n), p a function metavariable
  with the condition that p is a polynomial.  `SubstFor[x^n, P, x]` is then p(x), and
  `Coeff[P, x^n, k]` and `Expon[P, x^n]` are those of p.
* `BinomialQ[u, x]`: u is written a + b x^n with new parameters a, b, and n; the same for
  `TrinomialQ` (a + b x^n + c x^(2 n)) and `GeneralizedTrinomialQ`.
* `FunctionOfQ[v, u, x]`: u is written g(v), g a function metavariable.  `SubstFor[w, v, u, x]`
  is then w g(x).  `FunctionOfTrig[u, x]` is the linear term e + f x, f != 0, that u depends on.
* A test that only chooses between rules, or that the rule's identity does not need, is dropped.

`nonzero` gives the conditions that a wildcard is not 0 where RUBI's pattern cannot bind it to 0
(docs/fork-changes.md, "Nonzero conditions"), for these rules and for those with a special function.

It also reads `ReplaceAll[u, x -> t]`, `Sum` with an integer index, `GCD`, and the derivative
f'[x] of a function f where a rule with these tests uses them.
"""

from __future__ import annotations

# The heads these readings add to the generator's table: symbol -> (constant, module, domains).
HEADS = {
    "arith1#sum": ("OSR.Heads.finiteSum", "OSR.Heads.Sum", ("real", "complex")),
    "arith1#gcd": ("OSR.Heads.greatestCommonDivisor", "OSR.Heads.GCD", ("real", "complex")),
}
# Tests of form: whether a term is already written in a normal form.
MATCH_TESTS = {"BinomialMatchQ", "TrinomialMatchQ", "GeneralizedTrinomialMatchQ", "LinearMatchQ",
               "QuadraticMatchQ"}
SHAPES = {"BinomialQ", "TrinomialQ", "GeneralizedTrinomialQ"}
DEGREES = {"BinomialDegree": "BinomialQ", "TrinomialDegree": "TrinomialQ",
           "GeneralizedTrinomialDegree": "GeneralizedTrinomialQ"}
# A condition with one of these (or, under Not, one of DROPPED_NEGATIVE) is dropped where it is
# not read as a shape.
DROPPED = MATCH_TESTS | SHAPES | {"FunctionOfQ", "FunctionOfExponentialQ", "TryPureTanSubst",
                                  "IndependentQ"}
DROPPED_NEGATIVE = {"PolyQ", "PolynomialQ", "LinearQ"}
# The constructs read here: a rule blocked by one of them gets the reason of what is left.
READ = DROPPED | DROPPED_NEGATIVE | set(DEGREES) | {"FreeFactors", "ReplaceAll", "Sum", "GCD",
                                                    "Module", "Apply", "Integral",
                                                    "Identity"}
MARK = "\u0002"


def name(atom: str) -> str:
    return atom.split("_")[0].rstrip(".")


def walk(t):
    """t and its subterms (heads are not subterms)."""
    yield t
    if isinstance(t, list):
        for a in t[1:]:
            yield from walk(a)


def heads(t) -> set:
    return {s[0] for s in walk(t) if isinstance(s, list) and s and isinstance(s[0], str)}


def rewrite(t, f):
    """Bottom up: every subterm s becomes f(s)."""
    if isinstance(t, list):
        t = [t[0]] + [rewrite(a, f) for a in t[1:]]
    return f(t)


def replace(t, old, new):
    return rewrite(t, lambda s: new if s == old else s)


def names(t) -> set:
    return {name(s) for s in walk(t) if isinstance(s, str)} | {name(h) for h in heads(t)}


def times(*xs):
    xs = [a for a in xs if a != 1]
    return xs[0] if len(xs) == 1 else ["Multiply", *xs] if xs else 1


def nonzero_wildcards(P) -> list:
    """The wildcards of the pattern that no instance binds to 0, in pattern order: Mathematica
    evaluates 0 u to 0, u^0 to 1, and 0 + u to u, so a factor, an exponent, and a term `a_`
    without a default are never 0.  A term `a_.` can be (its default is 0), and so can the base
    of a power (0^x stays as it is) and any other argument."""
    out: dict[str, None] = {}

    def visit(t):
        if not isinstance(t, list):
            return
        for i, a in enumerate(t[1:]):
            if isinstance(a, str) and a[0].isalpha() and a[-1] in "_." and (
                    t[0] == "Multiply" or (t[0] == "Power" and i == 1)
                    or (t[0] == "Add" and a.endswith("_") and a[-2] != ".")):
                out[name(a)] = None
            visit(a)
    visit(P)
    return list(out)


def bases(P) -> list:
    """The wildcards of the pattern that are the base of a power, as F in F^(c x): Mathematica
    evaluates 1^u to 1, so no instance binds one to 1."""
    out: dict[str, None] = {}
    for t in walk(P):
        if isinstance(t, list) and t[0] == "Power" and isinstance(t[1], str) and t[1].endswith("_") \
                and not isinstance(t[2], int):
            out[name(t[1])] = None
    return list(out)


def excludes_zero(c, v) -> bool:
    """The condition c, on the wildcard v alone, already excludes 0."""
    if not isinstance(c, list):
        return False
    h, a = c[0], c[1:]
    if h == "Not":
        return a[0] in (["IntegerQ", v], ["RationalQ", v], ["EqQ", v, 0])
    if not a or a[0] != v:
        return False
    if h in ("FractionQ", "HalfIntegerQ", "PosQ", "NegQ"):
        return len(a) == 1
    if len(a) != 2 or not isinstance(a[1], int):
        return False
    k = a[1]
    return (h in ("GtQ", "IGtQ") and k >= 0 or h in ("LtQ", "ILtQ") and k <= 0
            or h in ("GeQ", "IGeQ") and k > 0 or h in ("LeQ", "ILeQ") and k < 0 or h == "NeQ" and k == 0
            or h == "EqQ" and k != 0)


def nonzero(pattern, P, cs: list, R, x: str, functions: set, linear: dict,
            given=frozenset()) -> tuple[list, list]:
    """The conditions v != 0 for the parameters that RUBI's `pattern` cannot bind to 0, P != 0 for
    such a polynomial P whose degree the rule uses, and v != 1 for `bases`; and their findings.  P, cs, and R are the
    rule as it is stated, `functions` its function metavariables, and `linear` the wildcards read
    as linear terms.  `given` holds the pairs (v, k) whose v != k the statement has already."""
    vs, polys, same, notes = [], [], {}, []
    candidates = [v for v in nonzero_wildcards(pattern) if v != x]
    for v in candidates:
        if v in functions:
            term = next((c[1] for c in cs if c[0] == "PolyQ" and v in names(["List", c[1]])), None)
            if term is not None and any(isinstance(t, list) and t[0] == "Expon" and t[1] == term
                                        for t in walk(["List", R, *cs])):
                polys.append((v, ["Coeff", term, x, ["Expon", term, x]]))
        elif v not in linear and v in names(P) and not any(excludes_zero(c, v) for c in cs):
            vs.append(v)
    for c in cs:  # EqQ[n2, 2 n]: n2 != 0 follows from n != 0
        if isinstance(c, list) and c[0] == "EqQ" and isinstance(c[1], str) and isinstance(c[2], list) \
                and len(c[2]) == 3 and c[2][0] == "Multiply" and isinstance(c[2][1], int) \
                and c[2][1] != 0 and isinstance(c[2][2], str):
            same[c[1]] = c[2][2]
    vs = [v for v in vs if same.get(v) not in candidates and (v, 0) not in given]
    if vs:
        notes.append(
            f"nonzero: RUBI's pattern cannot match with {' or '.join(v + ' = 0' for v in vs)}, because "
            "Mathematica evaluates 0 u to 0, u^0 to 1, and 0 + u to u; so the statement has the "
            f"{'condition' if len(vs) == 1 else 'conditions'} {', '.join(v + ' ≠ 0' for v in vs)}, "
            "which RUBI's rule leaves to its pattern.")
    for v, _ in polys:
        notes.append(
            f"nonzero: RUBI's pattern has {v} as a factor and cannot match with {v} = 0, and the rule "
            f"uses the degree of {v}; so the statement has the condition that the leading coefficient of "
            f"{v} is not 0.")
    ones = [v for v in bases(pattern) if v != x and v not in functions and v not in linear
            and v in names(P) and (v, 1) not in given]
    for v in ones:
        notes.append(
            f"nonzero: RUBI's pattern has a power with the base {v} and cannot match with {v} = 1, "
            f"because Mathematica evaluates 1^u to 1; so the statement has the condition {v} ≠ 1.")
    return ([["NeQ", v, 0] for v in vs] + [["NeQ", t, 0] for _, t in polys]
            + [["NeQ", v, 1] for v in ones]), notes


def is_reciprocal(t) -> bool:
    return isinstance(t, list) and t[0] == "Power" and t[2] == -1


def infix(t, level: int = 0) -> str:
    """A short text of a term, for findings (level: 1 in a sum, 2 in a product, 3 in a power)."""
    if not isinstance(t, list):
        return name(t) if isinstance(t, str) else str(t)
    h, args = t[0], t[1:]
    if h == "Add":
        s, own = " + ".join(infix(a, 1) for a in args).replace("+ -", "- "), 0
    elif h == "Multiply":
        above = [infix(a, 2) for a in args if not is_reciprocal(a) and a != -1]
        below = "".join("/" + infix(a[1], 3) for a in args if is_reciprocal(a))
        s, own = ("-" if -1 in args else "") + (" ".join(above) or "1") + below, 1
    elif h == "Power":
        s, own = ("1/" + infix(args[0], 3), 1) if args[1] == -1 else (
            infix(args[0], 3) + "^" + infix(args[1], 3), 2)
    else:
        inner = ", ".join(infix(a) for a in args)
        return "{" + inner + "}" if h == "List" else f"{infix(h)}[{inner}]"
    return f"({s})" if level > own else s


class Shapes:
    def __init__(self, P, constraints, R, x, unsupported):
        self.P, self.cs, self.R, self.x = P, list(constraints), R, x
        self.Unsupported = unsupported
        self.used = names(["List", P, R, *constraints])
        self.notes: list[str] = []
        self.functions: set[str] = set()  # function metavariables these readings introduce
        self.witnesses: set[str] = set()  # constants introduced for FreeFactors
        self.locals: dict[str, str] = {}  # repr of a With value -> RUBI's name for it
        self.with_used = False

    def fail(self, what, detail):
        raise self.Unsupported(what, detail)

    def fresh(self, *wanted) -> str:
        for w in [*wanted, *(f"{wanted[-1]}{i}" for i in range(1, 99))]:
            if w not in self.used:
                self.used.add(w)
                return w
        raise AssertionError(wanted)

    def result(self, f):
        """Rewrite the result and the conditions."""
        self.R = rewrite(self.R, f)
        self.cs = [rewrite(c, f) for c in self.cs]

    def wildcard(self, v) -> bool:
        """v is a wildcard of the pattern that stands for any term."""
        if not isinstance(v, str):
            return False
        atoms = {s for s in walk(self.P) if isinstance(s, str) and name(s) == v}
        free = {n for c in self.cs if c[0] == "FreeQ" for n in names(c[1])}
        return atoms <= {v + "_", v + "."} and bool(atoms) and v not in free

    def bind(self, v, term):
        """Write the wildcard v as `term` throughout."""
        self.P = replace(rewrite(self.P, lambda t: MARK if isinstance(t, str) and name(t) == v else t),
                         MARK, term)
        self.result(lambda t: term if t == v else t)

    # -------------------------------------------------------------- locals and conditions

    def unevaluated(self):
        """Integral[u, x] as Unintegrable[u, x]; Identity[u], which only delays evaluation, as u."""
        seen = heads(self.R)

        def f(t):
            if isinstance(t, list) and t[0] == "Identity" and len(t) == 2:
                return t[1]
            return ["Unintegrable", *t[1:]] if isinstance(t, list) and t[0] == "Integral" else t
        if "Integral" in seen:
            self.R = rewrite(self.R, f)
            self.notes.append("unevaluated integral: RUBI's Integral[u, x] is the integral of u left as it "
                              "is, and is read as the residual integral of u.")
        if "Identity" in seen:
            self.R = rewrite(self.R, f)
            self.notes.append("syntactic: RUBI's Identity[u] is u; it only delays Mathematica's evaluation.")

    def flatten(self):
        """Substitute the locals of With and Module; lift the conditions at the top."""
        if "IntHide" in heads(self.R):
            return  # shared residual integrals: left to the generator

        def flat(t, top):
            if not isinstance(t, list):
                return t
            if t[0] in ("With", "Module") and len(t) == 3:
                env = {}
                for s in t[1][1:]:
                    if isinstance(s, list) and s[0] == "Set" and len(s) == 3:
                        env[s[1]] = flat(s[2], False)
                        self.locals.setdefault(repr(env[s[1]]), s[1])
                    elif not any(isinstance(z, list) and z[0] == "Sum" and z[2][1] == s
                                 for z in walk(t[2])):
                        self.fail("Module", "Module with uninitialized locals")
                self.with_used = True
                return flat(rewrite(t[2], lambda s: env.get(s, s) if isinstance(s, str) else s), top)
            if t[0] == "Condition" and len(t) == 3 and top:
                self.cs.append(t[2])
                return flat(t[1], top)
            return [t[0]] + [flat(a, False) for a in t[1:]]

        self.R = flat(self.R, True)
        self.used = names(["List", self.P, self.R, *self.cs])

        def conjuncts(c):
            return [d for a in c[1:] for d in conjuncts(a)] if isinstance(c, list) and c[0] == "And" else [c]
        self.cs = [d for c in self.cs for d in conjuncts(c)]

    # -------------------------------------------------------------- functions of a term

    def derivatives(self):
        """f[x] and f'[x], written with Apply in the converted rule list."""
        found = set()
        if "UnknownHead" in heads(self.P):
            self.fail("UnknownHead", "a derivative of a function that the converted rule list does not "
                      "name (it has UnknownHead in its place)")

        def f(t):
            if not (isinstance(t, list) and t[0] == "Apply" and len(t) == 3
                    and isinstance(t[2], list) and t[2][0] == "List" and len(t[2]) == 2):
                return t
            h, arg = t[1], t[2][1]
            if h == ["Derivative", 1] and isinstance(arg, str):
                return ["\u0003", arg]
            if name(str(arg)) != self.x:
                return t
            v = h[1] if isinstance(h, list) and h[0] == "\u0003" else h
            if not isinstance(v, str):
                return t
            found.add(name(v))
            fx = [name(v), self.x]
            return ["D", fx, self.x] if isinstance(h, list) else fx

        def g(t):  # Apply[Derivative[1], …] is parsed with a list as its head
            if isinstance(t, list):
                return [g(a) if isinstance(a, list) else a for a in t]
            return t
        self.P = rewrite(g(self.P), f)
        self.result(f)
        if found:
            self.functions |= found
            self.cs = [["FreeQ", ["List"] + [v for v in c[1][1:] if name(v) not in found], c[2]]
                       if c[0] == "FreeQ" and isinstance(c[1], list) else c for c in self.cs]

    def linear_argument(self):
        """FunctionOfTrig[u, x]: the linear term that u depends on."""
        trig = {repr(t): t for t in walk(self.R) if isinstance(t, list) and t[0] == "FunctionOfTrig"}
        for t in trig.values():
            e, f = self.fresh("e", "v0"), self.fresh("f", "v1")
            linear = ["Add", e, ["Multiply", f, self.x]]
            self.cs = [c for c in self.cs if c != ["Not", ["FalseQ", t]]]
            self.result(lambda s: linear if s == t else s)
            self.R = replace(self.R, ["Coefficient", linear, self.x, 1], f)
            self.cs += [["FreeQ", ["List", e, f], self.x], ["NeQ", f, 0]]
            self.notes.append(
                f"linear argument: RUBI's FunctionOfTrig[{infix(t[1])}, x] returns the linear term v such "
                f"that {infix(t[1])} is written with trigonometric functions of v; it is stated as "
                f"{e} + {f} x for all {e} and {f} free of x with {f} ≠ 0. For hyperbolic functions RUBI "
                "returns an imaginary v, so those instances are covered over ℂ only.")

    def tested_term(self, v):
        """v without its FreeFactors: FunctionOfQ[w / FreeFactors[w, x], …] tests w."""
        if isinstance(v, list) and v[0] == "NonfreeFactors":
            return v[1]
        if isinstance(v, list) and v[0] == "Multiply":
            rest = times(*[a for a in v[1:] if not (is_reciprocal(a) and heads(a[1]) >= {"FreeFactors"}
                                                    and a[1][0] == "FreeFactors")])
            if ["Power", ["FreeFactors", rest, self.x], -1] in v[1:]:
                return rest
        return v

    def function_of(self):
        for c in list(self.cs):
            if c[0] != "FunctionOfQ" or len(c) not in (4, 5) or "SubstFor" not in heads(self.R):
                continue  # without SubstFor it only chooses this rule: see `drop`
            v, u = self.tested_term(c[1]), c[2]
            parts = u[1:] if isinstance(u, list) and u[0] == "Multiply" else [u]
            w = [a for a in parts if self.wildcard(a)]
            if len(w) != 1:
                self.fail("FunctionOfQ", "FunctionOfQ of a term that is not a wildcard")
            w = w[0]
            inverse = [a[1] if is_reciprocal(a) else ["Power", a, -1] for a in parts if a != w]
            factor = ["FreeFactors", v, self.x]

            def subst_for(t):
                if not (isinstance(t, list) and t[0] == "SubstFor"):
                    return t
                weight, at, of = t[1:4] if len(t) == 5 else [1, *t[1:3]]
                if of != u or self.tested_term(at) != v:
                    self.fail("SubstFor", "SubstFor of a term other than the one FunctionOfQ tests")
                return times(weight, [w, self.x if at == v else ["Multiply", factor, self.x]])
            self.R = rewrite(self.R, subst_for)
            self.cs.remove(c)
            if w in list(walk(self.R)):
                self.fail("FunctionOfQ", "a wildcard used both by itself and through SubstFor")
            term = times([w, v], *inverse)
            self.functions.add(w)
            self.bind(w, term)
            self.notes.append(
                f"function of a term: RUBI's {infix(c)} says that {infix(u)} is a function of "
                f"{infix(v)}. {w} is stated as {infix(term)}, {w} being a function metavariable, and "
                f"RUBI's SubstFor, which writes the variable for that term, as {w} at the variable. More "
                "general than RUBI's test, which accepts only the functions it can rewrite: here it is any "
                "function, with any domain. A counterexample refutes the rule as RUBI applies it only if "
                "RUBI's test accepts its function.")

    # -------------------------------------------------------------- polynomials in a power

    def polynomials(self):
        for c in list(self.cs):
            if c[0] != "PolyQ" or len(c) not in (3, 4) or c[2] == self.x:
                continue
            p, power = c[1], c[2]
            if isinstance(p, list) and p[0] == "Multiply" and p[1] == 1 and len(p) == 3:
                p = p[2]
            w = p[1] if is_reciprocal(p) else p
            if not self.wildcard(w):
                self.fail("PolyQ", "PolyQ of a term that is not a wildcard")
            self.cs.remove(c)
            own = ["\u0003", self.x]  # the polynomial itself, at the variable
            self.result(lambda t: [t[0], own, self.x, *t[3:]] if isinstance(t, list)
                        and t[0] in ("Coeff", "Expon") and t[1:3] == [w, power] else t)
            term = [w, power]
            self.functions.add(w)
            self.bind(w, ["Power", term, -1] if is_reciprocal(p) else term)
            self.result(lambda t: [w, self.x] if t == own else
                        t[1][1] if is_reciprocal(t) and is_reciprocal(t[1]) else
                        t[2] if t == ["Multiply", 1, term] else t)
            self.P = rewrite(self.P, lambda t: t[1][1] if is_reciprocal(t) and is_reciprocal(t[1]) else t)
            self.cs.append(["PolyQ", [w, self.x], self.x, *c[3:]])
            self.notes.append(
                f"polynomial in a power: RUBI's {infix(c)} says that {infix(p)} is a polynomial in "
                f"{infix(power)}" + (f" of degree {infix(c[3])}" if len(c) == 4 else "")
                + f". It is stated as {infix(term)}, {w} being a function metavariable with the condition "
                f"rubi1#PolyQ; Coeff and Expon in "
                f"{infix(power)} are those of {w}. As general as RUBI's test where {infix(power)} is "
                "defined.")

    def subst_for_power(self):
        """SubstFor[v, u, x] for u = p(v) or p(v^n): v becomes the variable."""
        def f(t):
            if not (isinstance(t, list) and t[0] == "SubstFor" and len(t) == 4):
                return t
            u = replace(t[2], t[1], MARK)
            if u == t[2] or self.x in list(walk(u)):
                self.fail("SubstFor", "SubstFor of a term that is not written with the substituted one")
            return replace(u, MARK, self.x)
        self.R = rewrite(self.R, f)

    # -------------------------------------------------------------- binomials and trinomials

    def binomials(self):
        for c in list(self.cs):
            if c[0] not in SHAPES or len(c) != 3 or c[2] != self.x:
                continue
            vs = c[1][1:] if isinstance(c[1], list) and c[1][0] == "List" else [c[1]]
            if not all(self.wildcard(v) for v in vs):
                continue  # a test of a compound term: see `drop`
            self.cs.remove(c)
            for v in vs:
                def monomial(k, e):
                    return ["Multiply", k, ["Power", self.x, e]]
                a, b = self.fresh(f"{v}0"), self.fresh(f"{v}1")
                if c[0] == "BinomialQ":
                    n = degree = self.fresh(f"{v}n")
                    ps, term = [a, b, n], ["Add", a, monomial(b, n)]
                else:
                    k, n = self.fresh(f"{v}2"), self.fresh(f"{v}n")
                    if c[0] == "TrinomialQ":
                        ps, degree = [a, b, k, n], n
                        term = ["Add", a, monomial(b, n), monomial(k, ["Multiply", 2, n])]
                    else:
                        q = self.fresh(f"{v}q")
                        ps, degree = [a, b, k, n, q], ["Add", n, ["Multiply", -1, q]]
                        term = ["Add", monomial(a, q), monomial(b, n),
                                monomial(k, ["Add", ["Multiply", 2, n], ["Multiply", -1, q]])]
                self.result(lambda t: degree if isinstance(t, list) and DEGREES.get(t[0]) == c[0]
                            and t[1] == v else t)
                self.bind(v, term)
                self.cs.append(["FreeQ", ["List", *ps], self.x])
                self.cs += [["NeQ", p, 0] for p in ps[1:]]
                self.notes.append(
                    f"shape: RUBI's {c[0]}[{v}, x] says that {v} is equivalent to {infix(term)} with "
                    f"{', '.join(ps[:-1])}, and {ps[-1]} free of x; {v} is stated so, with these as new "
                    f"parameters, and the conditions {', '.join(p + ' ≠ 0' for p in ps[1:])}, which RUBI's "
                    "test asks for too. At least as general as RUBI's test, which accepts only the terms it "
                    "can write so.")

    # -------------------------------------------------------------- dropped tests

    def drop(self):
        def relax(c):
            """The condition with the dropped tests read as satisfied ("True")."""
            if not isinstance(c, list):
                return c
            if c[0] in DROPPED:
                return "True"
            if c[0] == "Not":
                return "True" if heads(c[1]) & (DROPPED | DROPPED_NEGATIVE) else c
            if c[0] == "And":
                return ["And"] + [relax(a) for a in c[1:]]
            if c[0] == "Or":
                arms = [relax(a) for a in c[1:]]
                if "True" in arms or all(isinstance(a, list) and a[0] in DROPPED_NEGATIVE for a in arms):
                    return "True"
                return ["Or"] + arms
            return c
        dropped = [c for c in self.cs if relax(c) != c]
        self.cs = [r for r in map(relax, self.cs) if r != "True"]
        if dropped:
            one = len(dropped) == 1
            self.notes.append(
                f"syntactic: RUBI's {'; '.join(infix(c) for c in dropped)} only "
                f"{'chooses' if one else 'choose'} this rule over others, and the identity does not rely on "
                f"{'it' if one else 'them'}; read as satisfied. More general than RUBI's rule: a "
                "counterexample refutes the rule as RUBI applies it only if it also passes "
                f"{'it' if one else 'them'}.")

    # -------------------------------------------------------------- the free factor

    def free_factors(self):
        factors: dict[str, list] = {}
        pattern = names(self.P) - self.functions - {self.x}

        def f(t):
            if not (isinstance(t, list) and t[0] in ("FreeFactors", "NonfreeFactors") and len(t) == 3):
                return t
            key = repr(t[1])
            if key not in factors:
                c = self.fresh(self.locals.get(repr(["FreeFactors", *t[1:]]), "ff"), "ff")
                # A function of the term's parameters, as the integers of IntPart are.
                factors[key] = [c, *dict.fromkeys(s for s in walk(t[1]) if isinstance(s, str) and s in pattern
                                                  and not self.wildcard(s))]
                if len(factors[key]) == 1:
                    self.fail("FreeFactors", "FreeFactors of a term without parameters")
                self.notes.append(
                    f"free factor: RUBI's FreeFactors[{infix(t[1])}, x] is the product of its factors free "
                    f"of x, a constant that depends on how the term is written. It is stated as a constant {c} "
                    f"(a function metavariable of the term's parameters) with the condition {c} ≠ 0. More general "
                    "than RUBI's: the statement is for every nonzero constant, RUBI's included. A "
                    f"counterexample refutes the rule as RUBI applies it only if its {c} is RUBI's: 1 for a "
                    "function of a linear term, or the factor -1, i, or -i that Mathematica takes out of it, "
                    "as in tan(-x) = -tan(x) and tan(i x) = i tanh(x).")
            c = factors[key]
            return c if t[0] == "FreeFactors" else ["Multiply", t[1], ["Power", c, -1]]
        # Not[SumQ[NonfreeFactors[u, x]]] is a test of form: the generator drops it
        self.R = rewrite(self.R, f)
        self.cs = [c if "SumQ" in heads(c) else rewrite(c, f) for c in self.cs]
        self.witnesses |= {c[0] for c in factors.values()}
        self.cs += [["NeQ", c, 0] for c in factors.values()]

    # -------------------------------------------------------------- substitutions and sums

    def is_integer(self, t) -> bool:
        return isinstance(t, int) or any(
            isinstance(c, list) and c[0] in ("IntegerQ", "IGtQ", "ILtQ") and c[1] == t for c in self.cs)

    def replace_all(self):
        polys = {c[1] for c in self.cs if c[0] == "PolyQ" and isinstance(c[1], str)}
        applied = []

        def powers(t):
            """(x^r)^n = x^(r n) for an integer n, as Mathematica simplifies it."""
            if not (isinstance(t, list) and t[0] == "Power" and self.is_integer(t[2])
                    and isinstance(t[1], list) and t[1][0] in ("Power", "Sqrt")):
                return t
            b, r = t[1][1], t[1][2] if t[1][0] == "Power" else ["Power", 2, -1]
            if isinstance(r, list) and r[:2] == ["Multiply", 1] and len(r) == 3:
                r = r[2]
            return b if r == ["Power", t[2], -1] else ["Power", b, ["Multiply", t[2], r]]

        def f(t):
            if not (isinstance(t, list) and t[0] == "ReplaceAll" and len(t) == 3):
                return t
            u, rule = t[1:]
            if not (isinstance(rule, list) and rule[0] == "Rule" and rule[1] == self.x):
                self.fail("ReplaceAll", "a replacement of something other than the variable")
            if heads(u) & {"Coeff", "Expon", "PolynomialQuotient", "PolynomialRemainder", "Int", "D",
                           "Coefficient", "Sum"}:
                self.fail("ReplaceAll", "a replacement inside an operator on functions of x")
            if any(self.wildcard(s) and s not in polys for s in walk(u)):
                self.fail("ReplaceAll", "a replacement in a wildcard that may depend on x")
            applied.append(t)
            self.functions |= polys & set(s for s in walk(u) if isinstance(s, str))
            u = rewrite(u, lambda s: MARK if s == self.x else [s, MARK]
                        if isinstance(s, str) and s in polys else s)
            return rewrite(replace(u, MARK, rule[2]), powers)
        self.result(f)
        if applied:
            self.notes.append("replacement: RUBI's ReplaceAll[u, x -> t] is read as u with t for x, with "
                              "(x^r)^n written x^(r n) for an integer n, as Mathematica does.")

    def sums(self):
        found = []

        def f(t):
            if not (isinstance(t, list) and t[0] == "Sum" and len(t) == 3 and t[2][0] == "List"
                    and len(t[2]) == 4 and isinstance(t[2][1], str)):
                return t
            k, body = t[2][1], t[1]
            if k in names(["List", self.P, *(c for c in self.cs if "SumQ" not in heads(c))]):
                self.fail("Sum", "a summation index that is also a variable of the rule")
            out, inside = [], []
            for a in body[1:] if isinstance(body, list) and body[0] == "Multiply" else [body]:
                if k not in names(a):
                    out.append(a)
                elif isinstance(a, list) and a[0] == "Power" and isinstance(a[2], list) \
                        and a[2][0] == "Add" and k not in names(a[1]):
                    # b^(m + k) = b^m b^k: the binder's body has integer powers only
                    out += [["Power", a[1], e] for e in a[2][1:] if k not in names(e)]
                    inside += [["Power", a[1], e] for e in a[2][1:] if k in names(e)]
                else:
                    inside.append(a)
            found.append(t)
            return times(*out, ["Sum", times(*inside), t[2]])
        self.R = rewrite(self.R, f)
        if found:
            self.notes.append(
                "sum: RUBI's Sum[t, {k, a, b}] is the finite sum over the integers k from a to b (up to the "
                "integer part of b), stated as arith1#sum. The factors free of k are written outside the "
                "sum, and u^(m + k) as u^m u^k, which leaves the value unchanged.")

    def helpers(self):
        linear = {v for c in self.cs if c[0] == "LinearQ" for v in names(["List", c[1]])}
        parts = []

        def f(t):
            if not isinstance(t, list):
                return t
            if t[0] == "ExpandToSum" and len(t) == 4:  # u distributed over the expanded v: u v
                return ["ExpandToSum", ["Multiply", t[1], t[2]], t[3]]
            if t[0] == "Coeff" and len(t) == 4 and isinstance(t[1], str) and t[1] in linear:
                return ["Coefficient", *t[1:]]
            # m = Sign[m] Quotient[m, Sign[m]] + Mod[m, Sign[m]], the first an integer
            if t[0] == "Mod" and t[2] == ["Sign", t[1]]:
                parts.append(t[1])
                return ["FracPart", t[1]]
            if t[0] == "Multiply" and len(t) == 3 and isinstance(t[2], list) and t[2][0] == "Quotient" \
                    and t[1] == t[2][2] == ["Sign", t[2][1]]:
                return ["IntPart", t[2][1]]
            return t
        self.result(f)
        if parts:
            m = infix(parts[0])
            self.notes.append(
                f"integer quotient: RUBI's Sign[{m}] Quotient[{m}, Sign[{m}]] is an integer and Mod[{m}, "
                f"Sign[{m}]] is {m} minus it; they are read as IntPart[{m}] and FracPart[{m}] are, for every "
                "integer in place of RUBI's.")

    def run(self) -> "Shapes":
        for step in (self.unevaluated, self.flatten, self.derivatives, self.linear_argument, self.function_of,
                     self.polynomials, self.subst_for_power, self.binomials, self.replace_all,
                     self.drop, self.free_factors, self.sums, self.helpers):
            step()
        return self


def apply(P, constraints, R, x, unsupported) -> Shapes:
    """The rule without structural tests: fields P, cs, and R, and what the generator must know."""
    return Shapes(P, constraints, R, x, unsupported).run()


def convert(head: str, args: list, c):
    """Sum and GCD as core v2 heads, or None."""
    if head == "Sum" and len(args) == 2 and args[1][0] == "List" and len(args[1]) == 4:
        _, k, low, high = args[1]
        return ("bind", "arith1#sum", k, [c(args[0])], [c(low), c(high)])
    if head == "GCD" and len(args) == 2:
        return ("head", "arith1#gcd", [c(a) for a in args])
    return None
