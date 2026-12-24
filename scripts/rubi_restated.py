"""Rubi rules whose form is lost in a program or in the converted list, written out by hand.

`scripts/rubi_readings.py` uses these instead of the vendored text.  Each entry says why, and the
reason becomes a finding of the rule.  Terms are written in a short infix form (`term`): `u_` is a
wildcard of the pattern, `f[x]` with a small letter a function metavariable.
"""

from __future__ import annotations

import re

_TOKEN = re.compile(r"\s*(\d+|[A-Za-z][A-Za-z0-9]*_?|.)")


def term(text: str):
    """The FullForm term of a short infix text."""
    toks = _TOKEN.findall(text) + [""]
    pos = 0

    def take(t=None):
        nonlocal pos
        got = toks[pos]
        if t is not None and got != t:
            raise ValueError(f"{text!r}: {got!r} in place of {t!r}")
        pos += 1
        return got

    def many(close):
        out = []
        while toks[pos] != close:
            out.append(total())
            if toks[pos] == ",":
                take()
        take(close)
        return out

    def atom():
        t = take()
        if t == "(":
            e = total()
            take(")")
        elif t == "{":
            e = ["List", *many("}")]
        elif t == "-":
            e = ["Multiply", -1, power()]
        elif t.isdigit():
            e = int(t)
        elif t[:1].isalpha():
            e = t
        else:
            raise ValueError(f"{text!r}: unexpected {t!r}")
        while toks[pos] == "[":
            take()
            e = [e, *many("]")]
        return e

    def power():
        base = atom()
        if toks[pos] != "^":
            return base
        take()
        return ["Power", base, power()]

    def product():
        xs = [power()]
        while toks[pos] in ("*", "/"):
            xs.append(["Power", power(), -1] if take() == "/" else power())
        return xs[0] if len(xs) == 1 else ["Multiply", *xs]

    def total():
        xs = [product()]
        while toks[pos] in ("+", "-"):
            xs.append(["Multiply", -1, product()] if take() == "-" else product())
        return xs[0] if len(xs) == 1 else ["Add", *xs]

    e = total()
    take("")
    return e


_ROOTS = ("perfect power: RUBI takes the roots a and b (Rt) of the lowest and the highest coefficient of Px and "
          "asks whether Px = ({0})^n, n being the degree. Px is stated as ({0})^n for all nonzero a and b "
          "free of x and all integers n > 1. More general than RUBI's rule, which takes one choice of the "
          "roots.")


def _powers(first: int, base: str) -> dict:
    cs = ["FreeQ[{a, b, n}, x]", "IGtQ[n, 1]", "NeQ[a, 0]", "NeQ[b, 0]"]
    why = _ROOTS.format(base.replace("*", " "))
    return {
        f"1.4.1 #{first}": (f"u_*({base})^n", cs, f"Int[u*({base})^n, x]", why),
        f"1.4.1 #{first + 1}": (f"u_*(({base})^n)^p", cs + ["FreeQ[p, x]", "IntegerQ[p]"],
                                f"Int[u*({base})^(n*p), x]", why),
        f"1.4.1 #{first + 2}": (f"u_*(({base})^n)^p", cs + ["FreeQ[p, x]", "Not[IntegerQ[p]]"],
                                f"(({base})^n)^p/({base})^(n*p)*Int[u*({base})^(n*p), x]", why)}


_DERIVATIVE = (
    "derivative of a function: the converted rule list lost RUBI's Derivative[n][f][x] (it has UnknownHead or "
    "Apply in its place); the rule is taken from RUBI's source, 9.2 Derivative integration rules.m. {0} "
    "As general as RUBI's rule: any function is such a derivative where it has an antiderivative.")
_UP = _DERIVATIVE.format("Derivative[n - 1][f] is stated as a function metavariable g and Derivative[n][f] as "
                         "its derivative.")
_DOWN = _DERIVATIVE.format("For the negative n of this rule Derivative[n][f] is an integral of f; it is stated "
                           "as a function metavariable g, differentiable where it is defined, and "
                           "Derivative[n + 1][f] as its derivative.")
_PAIR = _DERIVATIVE.format("The lower derivatives of f and g are stated as function metavariables f and g, and "
                           "the derivatives one order higher as their derivatives.")
_FP = "(c*F^(a + b*x))^p"


def _product(a: str, b: str, v: str, weight: str, cond: list, outside: str = "") -> tuple:
    free = "FreeQ[{a, b, p, q}, x]" if a != b else "FreeQ[{a, p, q}, x]"
    return (f"u_*{outside}({a}*D[f[x], x]*g[x] + {b}*f[x]*D[g[x], x])",
            [free, *cond, f"FunctionOfQ[{v}, u, x]"],
            f"{weight}*Subst[Int[SubstFor[{v}, u, x], x], x, {v}]", _PAIR)


_D9 = _product("a", "a", "f[x]*g[x]", "a", [])
_D12 = _product("a", "b", "f[x]^(p + 1)*g[x]", "b", ["EqQ[a, b*(p + 1)]"], "f[x]^p*")
_D14 = _product("a", "b", "f[x]*g[x]^(q + 1)", "a", ["EqQ[a*(q + 1), b]"], "g[x]^q*")
_D16 = _product("a", "b", "f[x]^(p + 1)*g[x]^(q + 1)", "a/(p + 1)", ["EqQ[a*(q + 1), b*(p + 1)]"],
                "f[x]^p*g[x]^q*")
_D2 = (f"{_FP}*D[g[x], x]", ["FreeQ[{a, b, c, F, p}, x]"],
       f"{_FP}*g[x] - b*p*Log[F]*Int[{_FP}*g[x], x]", _UP)
_D4 = ("Sin[a + b*x]*D[g[x], x]", ["FreeQ[{a, b}, x]"],
       "Sin[a + b*x]*g[x] - b*Int[Cos[a + b*x]*g[x], x]", _UP)
_D5 = ("Cos[a + b*x]*D[g[x], x]", ["FreeQ[{a, b}, x]"],
       "Cos[a + b*x]*g[x] + b*Int[Sin[a + b*x]*g[x], x]", _UP)

_LINEAR = ("fractional powers of a linear term: RUBI's {0}[u, x] finds a linear term a + b x whose fractional "
           "powers, with the common denominator n, occur in u, and writes u as f((a + b x)^(1/n)). The "
           "integrand is stated so, f being a function metavariable, for all a, b ≠ 0, and integers n > 1. "
           "More general than RUBI's rule: any function f, not only one RUBI can find.")
_LINEAR_CS = ["FreeQ[{a, b, n}, x]", "IGtQ[n, 1]", "NeQ[b, 0]"]
_LINEAR_RULE = ("f[(a + b*x)^(1/n)]", _LINEAR_CS,
                "n/b*Subst[Int[x^(n - 1)*f[x], x], x, (a + b*x)^(1/n)]",
                _LINEAR.format("SubstForFractionalPowerOfLinear"))

_Q = "a + b*x + c*x^2"
_EULER = ("square root of a quadratic: RUBI's FunctionOfSquareRootOfQuadratic[u, x] writes u as a function of x "
          "and √(a + b x + c x^2) and applies an Euler substitution. u is stated as "
          "f(x, √(a + b x + c x^2)), f being a function metavariable, for all a, b, and c for which {0}. RUBI "
          "chooses the substitution by the signs of a and c; the formula needs only these conditions. More "
          "general than RUBI's rule, which applies it to the integrands EulerIntegrandQ accepts and to one of "
          "the three cases.")


def _euler(needs: list, words: str, at: str, root: str, weight: str, point: str) -> tuple:
    return (f"f[x, Sqrt[{_Q}]]", ["FreeQ[{a, b, c}, x]", *needs],
            f"2*Subst[Int[f[{at}, {root}]*{weight}, x], x, {point}]", _EULER.format(words))


_INVERSE = ("inverse function of a linear term: RUBI's InverseFunctionOfLinear[u, x] finds {0}[a + b x] in u, and "
            "SubstForInverseFunction writes u in terms of it. u is stated as f({0}[a + b x]), f being a "
            "function metavariable, for all a and b ≠ 0 with the relation to v that RUBI tests and all integers "
            "n. RUBI also asks for the sign of the discriminant of v, which over ℝ follows from the relation, and "
            "for n < 0, which the formula does not need. More general than RUBI's rule: any function f.")


def _inverse(name: str, square: int, minus: str, weight: str) -> tuple:
    disc = "(v1^2 - 4*v0*v2)"
    return (f"f[{name}[a + b*x]]*(v0 + v1*x + v2*x^2)^n",
            ["FreeQ[{a, b, v0, v1, v2, n}, x]", "IntegerQ[n]", "NeQ[b, 0]", "NeQ[v2, 0]",
             # Disc (a + b x)^2 ± v'^2 = 0, coefficient by coefficient
             *(f"EqQ[{disc}*{p} {'+' if square == 1 else '-'} {q}, 0]" for p, q in
               (("a^2", "v1^2"), ("2*a*b", "4*v1*v2"), ("b^2", "4*v2^2")))],
            f"{minus}(-{disc}/(4*v2))^n/b*Subst[Int[f[x]*{weight}, x], x, {name}[a + b*x]]",
            _INVERSE.format("Arc" + name[1:].capitalize()))


_PROPORTIONAL = "a power of a linear term: RUBI's PowerOfLinearQ[u, x] holds for a power of a linear term. "
_LINEAR_POWER = (_PROPORTIONAL + "u is stated as (d + e x)^k with new parameters, e ≠ 0, and then RUBI's z is "
                 "(d + e x)^(k m). For a u that RUBI cannot write as a pure power its z is u^m, and its "
                 "result only repeats the integral; that case is not stated.")

# key -> (pattern, conditions, result, finding)
_U, _V = "u0 + u1*x", "v0 + v1*x"
_LOG_FACTOR = (
    "locally constant factor in a logarithm: RUBI integrates with {0} in the logarithm, and Subst then replaces this "
    "term by {1} in the result. The two differ by the factor {2}, which does not change with x as long as "
    "no power crosses its branch cut. So RUBI's result is an antiderivative with this factor times {3} in the "
    "logarithm, for the constant value that the factor has near x, and the remaining integral is stated with "
    "the factor written out. The integrands are then equal, and what makes this RUBI's result is that the factor is "
    "constant near x: proved in Lean over ℂ, {4} in OSR/Toolkit/LogarithmFactor.lean.")
RESTATED = {
    **_powers(68, "a + b*x"), **_powers(121, "a + b*x^2"),
    "9.1 #1": _D2, "9.1 #2": _D4, "9.1 #3": _D5,
    "9.2d #1": ("D[g[x], x]", [], "g[x]", _UP), "9.2d #2": _D2, "9.2d #4": _D4, "9.2d #5": _D5,
    "9.2d #3": (f"{_FP}*g[x]", ["FreeQ[{a, b, c, F, p}, x]", "DifferentiableQ[g[x]]"],
                f"{_FP}*g[x]/(b*p*Log[F]) - 1/(b*p*Log[F])*Int[{_FP}*D[g[x], x], x]", _DOWN),
    "9.2d #6": ("Sin[a + b*x]*g[x]", ["FreeQ[{a, b}, x]", "DifferentiableQ[g[x]]"],
                "-Cos[a + b*x]*g[x]/b + 1/b*Int[Cos[a + b*x]*D[g[x], x], x]", _DOWN),
    "9.2d #7": ("Cos[a + b*x]*g[x]", ["FreeQ[{a, b}, x]", "DifferentiableQ[g[x]]"],
                "Sin[a + b*x]*g[x]/b - 1/b*Int[Sin[a + b*x]*D[g[x], x], x]", _DOWN),
    "9.2d #8": ("u_*D[g[x], x]", ["FunctionOfQ[g[x], u, x]"],
                "Subst[Int[SubstFor[g[x], u, x], x], x, g[x]]", _UP),
    "9.2d #9": _D9, "9.2d #10": _D9, "9.2d #11": _D9, "9.2d #12": _D12, "9.2d #13": _D12,
    "9.2d #14": _D14, "9.2d #15": _D12, "9.2d #16": _D16, "9.2d #17": _D16, "9.2d #18": _D16,
    "3.5 #44": (
        "f[Log[a*x^n]]/x", ["FreeQ[{a, n}, x]", "NeQ[a, 0]", "NeQ[n, 0]"],
        "1/n*Subst[Int[f[x], x], x, Log[a*x^n]]",
        "function of a logarithm: RUBI's FunctionOfLog[x u, x] writes x u as f(Log[a x^n]). u is stated as "
        "f(Log[a x^n])/x, f being a function metavariable, for all nonzero a and n. More general than RUBI's "
        "rule: any function f, not only one RUBI can find."),
    "9.3 #48": (
        "f[a + b*x]", ["FreeQ[{a, b}, x]", "NeQ[b, 0]"], "1/b*Subst[Int[f[x], x], x, a + b*x]",
        "function of a linear term: RUBI's FunctionOfLinear[u, x] writes u as f(a + b x). u is stated so, f "
        "being a function metavariable, for all a and b ≠ 0. More general than RUBI's rule: any function f, "
        "not only one RUBI can find."),
    "9.3 #49": (
        "f[(c*x)^k]/x", ["FreeQ[{c, k}, x]", "NeQ[c, 0]", "NeQ[k, 0]"],
        "1/k*Subst[Int[f[x]/x, x], x, (c*x)^k]",
        "function of a power: RUBI's PowerVariableExpn[u, 0, x] writes u as f((c x)^k). u is stated so, f being "
        "a function metavariable, for all nonzero c and k. More general than RUBI's rule: any function f, not "
        "only one RUBI can find."),
    "9.3 #50": (
        "f[x^k]*x^m", ["FreeQ[{k, m}, x]", "IntegerQ[m]", "NeQ[m, -1]", "IGtQ[k, 1]", "IntegerQ[(m + 1)/k]"],
        "1/k*Subst[Int[x^((m + 1)/k - 1)*f[x], x], x, x^k]",
        "function of a power: RUBI's PowerVariableExpn[u, m + 1, x] writes u as f(x^k), k > 1 being a common "
        "divisor of m + 1 and the exponents of x in u. u is stated so, f being a function metavariable, for "
        "every integer k > 1 that divides m + 1. (The factor c that RUBI's function also returns is 1 for "
        "m ≠ -1.) More general than RUBI's rule: any function f, not only one RUBI can find."),
    "9.3 #34": _LINEAR_RULE, "9.3 #62": _LINEAR_RULE,
    "3.5 #39": (
        "f[(d + e*x)^(1/n)]*(a + b*Log[g[(d + e*x)^(1/n)]])",
        ["FreeQ[{a, b, d, e, n}, x]", "IntegerQ[n]", "NeQ[n, 0]", "NeQ[e, 0]"],
        "n/e*Subst[Int[x^(n - 1)*f[x]*(a + b*Log[g[x]]), x], x, (d + e*x)^(1/n)]",
        _LINEAR.format("SubstForFractionalPowerOfLinear").replace("a + b x", "d + e x").replace(
            "all a, b ≠ 0, and integers n > 1", "all d, e ≠ 0, and all integers n ≠ 0, not only n > 1").replace("writes u as f((d + e x)^(1/n)). The integrand is stated so, f "
            "being a function metavariable,", "writes u as a function of (d + e x)^(1/n). RFx and the argument of "
            "the logarithm are stated as f and g of it, function metavariables,").replace("any function f", "any f and g")),
    "9.3 #35": (
        "f[((a + b*x)/(c + d*x))^(1/n)]",
        ["FreeQ[{a, b, c, d, n}, x]", "IGtQ[n, 1]", "NeQ[d, 0]", "NeQ[b*c - a*d, 0]"],
        "n*(b*c - a*d)*Subst[Int[x^(n - 1)*f[x]/(b - d*x^n)^2, x], x, ((a + b*x)/(c + d*x))^(1/n)]",
        "fractional powers of a quotient: RUBI's SubstForFractionalPowerOfQuotientOfLinears[u, x] finds a "
        "quotient (a + b x)/(c + d x) whose fractional powers, with the common denominator n, occur in u, and "
        "writes u as a function f of ((a + b x)/(c + d x))^(1/n). u is stated so, f being a function "
        "metavariable, for all a, b, c, and d with d ≠ 0 and b c - a d ≠ 0 (else the quotient is free of x or "
        "linear) and integers n > 1. More general than RUBI's rule: any function f."),
    "3.2.2 #15": (
        f"w_*(A + B*Log[e*({_U})^n*({_V})^mn])^p", ["FreeQ[{e, A, B, n, mn, p, u0, u1, v0, v1}, x]", "EqQ[n + mn, 0]"],
        f"Int[w*(A + B*Log[e*(({_U})^n/(({_V})^n*(({_U})/({_V}))^n))*(({_U})/({_V}))^n])^p, x]", _LOG_FACTOR.format(
            "e (u/v)^n", "e u^n/v^n", "u^n/(v^n (u/v)^n)", "(u/v)^n", "quotient_factor_eventually_const") + " u and v are stated as u0 + u1 x and v0 + "
        "v1 x, and RUBI's test that n is not an integer only chooses the rule. Over ℝ the factor "
        "is 1 wherever the integrand has a value."),
    "3.3 #50": (
        "u_*(a + b*Log[c*(d*(e + f*x)^m)^n])^p", ["FreeQ[{a, b, c, d, e, f, m, n, p}, x]"],
        "Int[u*(a + b*Log[c*((d*(e + f*x)^m)^n/(d^n*(e + f*x)^(m*n)))*d^n*(e + f*x)^(m*n)])^p, x]",
        _LOG_FACTOR.format("c d^n (e + f x)^(m n)", "c (d (e + f x)^m)^n",
                           "(d (e + f x)^m)^n/(d^n (e + f x)^(m n))", "d^n (e + f x)^(m n)", "power_factor_eventually_const")),
    "9.3 #52": _euler(["NeQ[b^2 - 4*a*c, 0]", "Defined[Sqrt[a]]"], "b^2 ≠ 4 a c and √a has a value", "(-b + 2*Sqrt[a]*x)/(c - x^2)",
                      "(c*Sqrt[a] - b*x + Sqrt[a]*x^2)/(c - x^2)",
                      "(c*Sqrt[a] - b*x + Sqrt[a]*x^2)/(c - x^2)^2", f"(-Sqrt[a] + Sqrt[{_Q}])/x"),
    "9.3 #53": _euler(["NeQ[b^2 - 4*a*c, 0]", "Defined[Sqrt[c]]"], "b^2 ≠ 4 a c and √c has a value", "(-a + x^2)/(b + 2*Sqrt[c]*x)",
                      "(a*Sqrt[c] + b*x + Sqrt[c]*x^2)/(b + 2*Sqrt[c]*x)",
                      "(a*Sqrt[c] + b*x + Sqrt[c]*x^2)/(b + 2*Sqrt[c]*x)^2", f"Sqrt[c]*x + Sqrt[{_Q}]"),
    "9.3 #54": _euler(["NeQ[Sqrt[b^2 - 4*a*c], 0]", "NeQ[c, 0]"],
                      "√(b^2 - 4 a c) has a value and is not 0, and c ≠ 0",
                      "-(b*c + c*Sqrt[b^2 - 4*a*c] + (-b + Sqrt[b^2 - 4*a*c])*x^2)/(2*c*(c - x^2))",
                      "-Sqrt[b^2 - 4*a*c]*x/(c - x^2)", "(-Sqrt[b^2 - 4*a*c]*x/(c - x^2)^2)",
                      f"2*c*Sqrt[{_Q}]/(b - Sqrt[b^2 - 4*a*c] + 2*c*x)"),
    "5.3.7 #74": _inverse("Atan", 1, "", "Sec[x]^(2*(n + 1))"),
    "5.3.7 #75": _inverse("Acot", 1, "-", "Csc[x]^(2*(n + 1))"),
    "7.3.7 #69": _inverse("Atanh", -1, "", "Sech[x]^(2*(n + 1))"),
    "7.3.7 #70": _inverse("Acoth", -1, "", "(-Csch[x]^2)^(n + 1)"),
    "2.3 #103": (
        "f[F^(a + b*x)]", ["FreeQ[{F, a, b}, x]", "NeQ[b, 0]", "NeQ[F, 0]", "NeQ[F, 1]"],
        "1/(b*Log[F])*Subst[Int[f[x]/x, x], x, F^(a + b*x)]",
        "function of an exponential: RUBI's FunctionOfExponential[u, x] is the exponential v = F^(a + b x) that "
        "u is a function of, and FunctionOfExponentialFunction[u, x] that function at x. u is stated as f(v), "
        "f being a function metavariable, and v/D[v, x] is written out as 1/(b Log[F]). More general than "
        "RUBI's rule: any function f."),
    "9.4 #21": (
        "f[u]/(a + b*u_^n)", ["FreeQ[{a, b, n}, x]", "IGtQ[n, 0]", "PolyQ[f[x], x]"],
        "Int[f[u]/(a + b*u^n), x]",
        "polynomial in a term: RUBI's PolynomialInQ[v, u, x] says that v is a polynomial in u, and "
        "PolynomialInSubst[v, u, x] is that polynomial. v is stated as f(u), f being a function metavariable "
        "with the condition rubi1#PolyQ. As general as RUBI's test."),
    "3.4 #30": (
        "Pq_^m*Log[p[x]/q[x]]",
        ["FreeQ[m, x]", "IntegerQ[m]", "PolyQ[Pq, x]", "PolyQ[p[x], x]", "PolyQ[q[x], x]",
         "AgreeQ[Pq^m*(1 - p[x]/q[x]), k[m]*D[p[x]/q[x], x]]"],
        "k[m]*PolyLog[2, 1 - p[x]/q[x]]",
        "constant quotient: RUBI's C is Pq^m (1 - u)/D[u, x], and the rule asks that it is free of x. It is "
        "stated as a constant k (a function metavariable of m) with Pq^m (1 - u) = k D[u, x] wherever both "
        "sides are defined (osr1#agree). The rational function u is stated as p/q, p and q being function "
        "metavariables with the condition rubi1#PolyQ. RUBI's test on the exponents of u only chooses this "
        "rule and is not stated, so the statement is more general."),
    "2.1 #14": (
        "((d + e*x)^k)^m*(a + b*(F^(g*(v0 + v1*x)))^n)^p",
        ["FreeQ[{F, a, b, d, e, g, k, m, n, p, v0, v1}, x]", "NeQ[e, 0]", "NeQ[v1, 0]", "Not[IntegerQ[m]]"],
        "((d + e*x)^k)^m/(d + e*x)^(k*m)*Int[(d + e*x)^(k*m)*(a + b*(F^(g*(v0 + v1*x)))^n)^p, x]",
        _LINEAR_POWER + " v is stated as v0 + v1 x with v1 ≠ 0."),
    "2.3 #107": (
        "w_*((d + e*x)^k)^m*F^(c*(v0 + v1*x))",
        ["FreeQ[{F, c, d, e, k, m, v0, v1}, x]", "PolyQ[w, x]", "NeQ[e, 0]", "NeQ[v1, 0]", "Not[IntegerQ[m]]"],
        "((d + e*x)^k)^m/(d + e*x)^(k*m)*Int[w*(d + e*x)^(k*m)*F^(c*(v0 + v1*x)), x]",
        _LINEAR_POWER + " v is stated as v0 + v1 x with v1 ≠ 0."),
    "4.7.5 #12*": (
        "(a*Sin[c + d*x] + b*Sin[e + f*x])^p",
        ["FreeQ[{a, b, c, d, e, f, p}, x]", "ILtQ[p, 0]", "NeQ[d, 0]", "NeQ[f, 0]", "EqQ[d*e - c*f, 0]",
         "RationalQ[f/d]"],
        "Int[(a*Sin[Denominator[f/d]*(c/Denominator[f/d] + d*x/Denominator[f/d])] + "
        "b*Sin[Denominator[f/d]*f*(c/Denominator[f/d] + d*x/Denominator[f/d])/d])^p, x]",
        "correction: RUBI's rule names c, d, e, and f, which its pattern (a sin[u] + b sin[v])^p does not bind, so "
        "its condition on them never holds. It is stated with u = c + d x and v = e + f x, as the condition and "
        "the result mean them."),
}
