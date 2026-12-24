#!/usr/bin/env python3
"""Test the ranges of data/condition-ranges.tsv with numbers.

    python3 scripts/check_ranges.py [RULE_ID ...] [--samples N] [--digits N]

For each rule and each domain, random small parameter values are drawn.  At a few points x where
the integrand has a value, the derivative of the result, with the integrands in place of the
integrals that remain, is compared with the integrand.  The formula fails if they differ or if the
result or a new integrand has no value; "has a value" is the rule of OSR/Interp.lean.

A condition is wrong if the formula fails although all conditions hold, and a range is not exact if
the formula holds although a condition fails (and the integrand is not 0).  Both are printed with
the values.  A sample counts as a failure only if it also fails with many more digits: a value that is
small but not 0, such as a high power of a large base in a denominator, must not be read as 0.
`--digits` sets their number, 120 by default.  Where exponentials get as large as 10^800, more are
needed: the coefficient of an integral that remains is the difference of two such values.
This is a test with samples, not a proof.  It needs mpmath.

Too few points x can make an exact range look sufficient only, so a sample that seems to hold outside
the conditions is tested at more points.  Inside the conditions the few points are enough, since
there the rule is proved.  Over ℝ it is also tested at the zeros of the radicands: √(1 + sin x) is 0
at x = -π/2 and positive around it, so a result with 1/√(1 + sin x) has no value at a point where the
integrand has one.

The integrals that remain get random values that are not 0, new ones in each sample.  The result is
linear in them, so a coefficient that contains x adds its derivative times such a value: a formula
with a wrong coefficient of this kind fails here, although it would pass with the value 0.

Points on a branch cut that the rule leaves out are not sampled.  A rule with free functions such as v(x) is not tested, and the script says so; it must not be claimed
exact by samples.  A function of parameters only, such as s(a, b), is a constant: it gets random values
like a parameter.

Some samples make one condition u ≠ 0 of the statement false, by the value of a parameter that u is
linear in, so that a rare case such as b² = 4 a c occurs.  A range without a single sample outside it
must not be claimed exact, unless the statement has no condition at all.

A test such as (c + d)/b > 0 can hold over ℂ for parameters that are not real, such as c = 1, d = i, and
b = 2 + 2i, and random complex values almost never meet it.  So over ℂ a rule with such a test also gets
samples made for it (`aligned`): each parameter is real or imaginary, and then the tests are solved for
parameters they are linear in.  They are tested at more points off the real axis.

A condition that does not follow from RUBI's tests has a row "added", which says whether RUBI's
rule fails or has no value without it.  Samples test that too: RUBI's tests and the other conditions
hold in them, and this one does not.

Two rules that Lean proves over ℝ (SELF_TEST) are always run first, as a test of this script, and
then a rule without the condition it needs (MUST_FAIL), whose formula must fail in every sample, and
one (MUST_BE_FOUND) that fails only for parameters that `aligned` finds.
"""
from __future__ import annotations

import argparse
import contextlib
import fractions
import pathlib
import random
import re
import signal
import sys
import time

import mpmath as mp

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import state_rubi_rules as st  # noqa: E402

mp.mp.dps = 30
TOL = mp.mpf(10) ** -12
# Rules whose integrands take very small values, with the conditions of the variant that Lean proves
# over ℝ: the formula must hold in every sample inside the conditions.
SELF_TEST = {"integration.rubi_6_7_8_r28": [("int", ("var", "p"))],
             "integration.rubi_6_7_8_r32": [("int", ("var", "p"))]}
# (a csc(e+fx))^m (b sec(e+fx))^n / tan(e+fx)^n is the factor of the remaining integral.  It is
# constant only if m + n = 0, the condition of this rule that is replaced by m + n ≠ 0 here.
MUST_FAIL = {"integration.rubi_4_1_0_3_r11": ("eq", ("app2", "add", ("var", "m"), ("var", "n")), ("int", 0))}
# √(b sin)/√(c + d sin) without the condition d² > 0: RUBI's tests also allow an imaginary d, and there
# the derivative of the result is minus the integrand in a part of the plane.
MUST_BE_FOUND = {"integration.rubi_4_1_2_1_r75": ("gt", ("pow", ("var", "d"), ("int", 2)), ("int", 0))}
# Points x on both sides of 0, and in several half periods of sin and cos.
POINTS = ("0.37", "1.71", "-0.63", "2.6", "-2.3", "4.4", "-7.1")
POOL = [mp.mpf(k) / 2 for k in (-6, -4, -3, -2, -2, -1, 0, 0, 1, 2, 2, 3, 4, 4, 5, 6)]  # the parameters
COMPLEX = [mp.mpc(p, q) for p in (-1, 0, 1, 2) for q in (-1, 1, 0.5)]
# Where the formula seems to hold outside the conditions, this many more points between -12.4 and
# 12.4 are used: a few points can miss a combination of the signs of sin and cos.
MORE_POINTS = 32
# A range claimed exact with fewer samples than this outside it is reported as hardly tested.
FEW = 10
DIGITS = 120


@contextlib.contextmanager
def many_digits(more: int = 0):
    global TOL
    old = TOL
    with mp.workdps(DIGITS + more):
        TOL = mp.mpf(10) ** -80
        try:
            yield
        finally:
            TOL = old


class NoValue(Exception):
    pass


def near(u, v) -> bool:
    return abs(u - v) <= TOL * (1 + abs(u) + abs(v))


def is_int(u) -> bool:
    return abs(mp.im(u)) < TOL and near(mp.re(u), mp.nint(mp.re(u)))


def fraction(u):
    """The fraction that a value stands for, or None.  Samples are floating-point numbers, which cannot
    show that a number is irrational.  Tested is that u is real and a fraction with a denominator of at
    most 1000, up to rounding; the parameters are multiples of 1/2, or follow from such numbers."""
    if abs(mp.im(u)) > TOL:
        return None
    q = fractions.Fraction(mp.nstr(mp.re(u), 25)).limit_denominator(1000)
    return q if near(u, mp.mpf(q.numerator) / q.denominator) else None


def slit(u) -> bool:
    return mp.re(u) > TOL or abs(mp.im(u)) > TOL


# Time limits in seconds: for one sample, and for all samples of a rule in one domain.
VALUE_SECONDS, RULE_SECONDS = 1.5, 60


class NotComputed(Exception):
    """The function has a value that mpmath does not compute; the sample is left out."""


class Domain:
    def __init__(self, name: str):
        self.name, self.real = name, name == "real"

    def ordered(self, u, v) -> bool:
        return abs(mp.im(u)) < TOL and abs(mp.im(v)) < TOL

    def lt(self, u, v) -> bool:
        return self.ordered(u, v) and mp.re(v) - mp.re(u) > TOL

    def power(self, u, p):
        zero = abs(u) < TOL
        if not (mp.re(u) > TOL if self.real else slit(u)) and (zero or not is_int(p)):
            raise NoValue
        return mp.power(u, int(mp.nint(mp.re(p)))) if is_int(p) else mp.power(u, p)

    def root(self, u, n):
        if not near(n, 2) or (mp.re(u) < -TOL if self.real else not slit(u) and abs(u) > TOL):
            raise NoValue
        return mp.sqrt(u) if abs(u) > TOL else mp.mpf(0)


NONZERO = {"tan": mp.cos, "sec": mp.cos, "csc": mp.sin, "cot": mp.sin, "csch": mp.sinh, "coth": mp.sinh}
FUNCTIONS = {n: getattr(mp, n) for n in ("sin", "cos", "tan", "sec", "csc", "cot", "sinh", "cosh", "tanh", "sech",
                                        "csch", "coth", "exp")} | {"arctan": mp.atan, "neg": lambda u: -u, "arcsin": mp.asin,
                                                    "arccos": mp.acos, "arcsinh": mp.asinh, "arccosh": mp.acosh,
                                                    "arctanh": mp.atanh, "abs": abs}
# Where the inverse functions have a value, over ℝ and over ℂ, as in OSR/Interp.lean.
INVERSE = {"arcsin": (lambda u: abs(u) <= 1, lambda u: slit(1 - u ** 2)),
           "arccos": (lambda u: abs(u) <= 1, lambda u: slit(1 - u ** 2)),
           "arcsinh": (lambda u: True, lambda u: slit(u ** 2 + 1)),
           "arccosh": (lambda u: u >= 1, lambda u: slit(u - 1)),
           # 1 and -1 themselves, computed with a rounding error, are not inside either.
           "arctanh": (lambda u: 1 - abs(u) > TOL, lambda u: slit(1 + u) and slit(1 - u)),
           "arctan": (lambda u: True, lambda u: not near(u, 1j) and not near(u, -1j))}
HEADS = {"Erf": mp.erf, "Erfi": mp.erfi, "ProductLog": mp.lambertw,
         "EllipticF": mp.ellipf, "EllipticE": lambda *a: mp.ellipe(*a), "AppellF1": mp.appellf1,
         "Hypergeometric2F1": mp.hyp2f1, "EllipticPi": lambda *a: mp.ellippi(*a),
         "PolyLog": lambda s, z: mp.polylog(s, z) if abs(mp.im(z)) > TOL else mp.re(mp.polylog(s, z))}


@contextlib.contextmanager
def time_limit(seconds: float):
    """Raise NotComputed after this time: mpmath can take minutes for one value of AppellF1."""
    def stop(*_):
        raise NotComputed
    old = signal.signal(signal.SIGALRM, stop)
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try:
        yield
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old)


def constant(e) -> str:
    """The name in `env` of a function of parameters, as a constant."""
    return e[1] + "()"


def constants(e, x: str) -> dict:
    """The functions in e whose arguments are free of x, as names in `env`."""
    out = {}
    if isinstance(e, (tuple, list)):
        if isinstance(e, tuple) and len(e) > 2 and e[0] == "fn" and x not in names(list(e[2]), {}):
            out[constant(e)] = None
        for a in e:
            out |= constants(a, x)
    return out


def nonpos_int(u) -> bool:
    return is_int(u) and mp.re(u) < 0.5


def binomial_factor(z, p) -> bool:
    """Whether (1 - z)^(-p) has a value: z is off the cut from 1, or the factor is a polynomial."""
    return slit(1 - z) or nonpos_int(p)


# The value of φ where `complex_pi` was called first, for the point x that is tested.
PI_START: dict = {}


def complex_pi(n, phi, m):
    """EllipticPi over ℂ (OSR/Heads/EllipticPi.lean), up to a constant.  Its derivative in φ is the
    integrand wherever it has a value, so near the point that is tested it is the integral from there.
    The constant is not 0, so that a factor of EllipticPi that is not constant is seen."""
    s = mp.sin(phi) ** 2
    if not (slit(1 - m * s) and slit(1 - n * s)):
        raise NoValue
    pole = near(mp.im(n), 0) and mp.re(n) > 1 - TOL
    if abs(mp.re(phi)) >= mp.pi / 2 and (near(n, 1) or near(m, 1) or near(n, m) and pole):
        raise NoValue
    start = PI_START.setdefault((mp.nstr(n, 15), mp.nstr(m, 15)), phi)
    h, a = phi - start, mp.sqrt(mp.mpf(3) / 5)
    if abs(h) > 0.01:  # on the other side of a jump of φ: the constant is another one
        return mp.mpf("0.4371")
    f = [1 / ((1 - n * mp.sin(z) ** 2) * mp.sqrt(1 - m * mp.sin(z) ** 2)) for z in (
        start + h / 2 * (1 - a), start + h / 2, start + h / 2 * (1 + a))]
    return mp.mpf("0.7123") + h / 18 * (5 * f[0] + 8 * f[1] + 5 * f[2])


# Where a function has a value, as in OSR/Heads.
DOMAINS = {"Hypergeometric2F1": lambda a, b, c, z: any(
               near(c, v + 1) and not nonpos_int(v) and binomial_factor(z, u) for u, v in ((a, b), (b, a))),
           "AppellF1": lambda a, b1, b2, c, x, y:
               near(c, a + 1) and not nonpos_int(a) and binomial_factor(x, b1) and binomial_factor(y, b2),
           "PolyLog": lambda s, z: slit(1 - z)}


def real_pi_domain(n, phi, m) -> bool:
    """Whether EllipticPi has a value over ℝ (OSR/Heads/EllipticPi.lean); mpmath also continues it past
    the points where 1 - m sin² θ = 0 and for |φ| ≥ π/2 with n = 1."""
    far = abs(phi) >= mp.pi / 2
    return (m * (1 if far else mp.sin(phi) ** 2) < 1 - TOL and not near(n * mp.sin(phi) ** 2, 1)
            and not (far and near(n, 1)))


def exp_integral_ei(z, D: Domain):
    """ExpIntegralEi as OSR/Heads/ExpIntegralEi.lean defines it; over ℝ with log |z|."""
    if abs(z) < TOL if D.real else not slit(z):
        raise NoValue
    return mp.euler + mp.log(abs(z) if D.real else z) + z * mp.hyp2f2(1, 1, 2, 2, z)


def fraction_part(name: str, z):
    """Numerator[z] or Denominator[z], which have a value only where z is rational (see `fraction`)."""
    q = fraction(z)
    if q is None:
        raise NoValue
    return mp.mpf(q.numerator if name == "Numerator" else q.denominator)


def gamma(args: list, D: Domain):
    """Gamma[a] and the upper incomplete Gamma[a, z] (OSR/Heads/Gamma.lean, IncompleteGamma.lean)."""
    a = args[0]
    if len(args) == 1:
        if nonpos_int(a):
            raise NoValue
        return mp.gamma(a)
    z = args[1]
    if not (mp.re(z) > TOL if D.real else slit(z)) and not (is_int(a) and mp.re(a) > TOL):
        raise NoValue
    return mp.gammainc(a, z)


def value(e, env, D: Domain):
    k = e[0]
    if k == "var":
        return env[e[1]]
    if k == "int":
        return mp.mpf(e[1])
    if k == "fn" and constant(e) in env:
        return env[constant(e)]
    if k == "bind" and e[1] == "arith1#sum":
        lo, hi = (mp.re(value(a, env, D)) for a in e[4])
        return mp.fsum(value(e[3][0], env | {e[2]: mp.mpf(i)}, D) for i in range(int(lo), int(mp.floor(hi + TOL)) + 1))
    if k == "pi" or e == ("const", "pi"):
        return mp.pi
    if k == "app1":
        u = value(e[2], env, D)
        if e[1] in NONZERO and abs(NONZERO[e[1]](u)) < TOL:
            raise NoValue
        if e[1] == "ln":
            if abs(u) < TOL or D.real and mp.re(u) < 0:
                raise NoValue
            return mp.log(u)
        if e[1] in INVERSE and not INVERSE[e[1]][0 if D.real else 1](mp.re(u) if D.real else u):
            raise NoValue
        return FUNCTIONS[e[1]](u)
    if k == "app2":
        u, v = value(e[2], env, D), value(e[3], env, D)
        return {"add": lambda: u + v, "sub": lambda: u - v, "mul": lambda: u * v,
                "root": lambda: D.root(u, v)}[e[1]]()
    if k == "pow":
        u, p = value(e[1], env, D), value(e[2], env, D)
        if e[2][0] == "int" and e[2][1] >= 0:
            return u ** e[2][1]
        return D.power(u, p)
    if k == "head":
        name, args = e[1].rsplit("#", 1)[-1], [value(a, env, D) for a in e[2]]
        if name == "i":
            if D.real:
                raise NoValue
            return mp.mpc(0, 1)
        if name == "ProductLog" and abs(mp.im(args[0])) < TOL and mp.re(args[0]) <= -mp.exp(-1):
            raise NoValue
        if name in DOMAINS and not DOMAINS[name](*args):
            raise NoValue
        if name == "EllipticPi" and not D.real:
            return complex_pi(*args)
        if name == "EllipticPi" and not real_pi_domain(*args):
            raise NoValue
        try:
            if name == "ExpIntegralEi":
                return exp_integral_ei(*args, D)
            if name in ("Numerator", "Denominator"):
                return fraction_part(name, *args)
            if name == "Gamma":
                return gamma(args, D)
            return HEADS[name](*args)
        except (TypeError, ValueError, mp.libmp.NoConvergence):  # some complex parameters, AppellF1 far from 0
            raise NotComputed from None
    raise ValueError(f"no value for {e}")


def holds(c, env, D: Domain) -> bool:
    if c[0] == "or":
        return holds(c[1], env, D) or holds(c[2], env, D)
    try:
        us = [value(e, env, D) for e in c[1:]]
    except NoValue:
        return False
    u, v = us[0], us[-1]
    return {"ne": lambda: not near(u, v), "eq": lambda: near(u, v), "gt": lambda: D.lt(v, u),
            "ge": lambda: D.lt(v, u) or near(u, v), "int": lambda: is_int(u), "nint": lambda: not is_int(u),
            "rat": lambda: fraction(u) is not None, "nrat": lambda: fraction(u) is None, "defined": lambda: True}[c[0]]()


def formula(d, env, points, holes, D: Domain) -> bool | None:
    """Whether the formula holds at the points; None if the integrand has no value there or is 0.
    `holes` has the values of the integrals that remain."""
    ok = formula_once(d, env, points, holes, D)
    if ok is False:
        with many_digits(size_in_digits(d["result"], env | holes, d["x"], points, D)):
            ok = formula_once(d, env, points, holes, D)
    return ok


def size_in_digits(e, env, x, points, D: Domain) -> int:
    """The digits before the point of the largest value of e.  The factor of a remaining integral I is
    found as the difference between the results for I + 1 and for I, which needs them.  A sample that
    needs more than 3000 is left out."""
    size = 0
    for t in points:
        try:
            found = value(e, env | {x: t}, D)
            if found and mp.isfinite(found):  # mp.mag(0) is not an integer
                size = max(size, mp.mag(found) // 3)
        except (NoValue, ZeroDivisionError, ValueError, OverflowError):
            pass
    if size > 3000:
        raise NotComputed
    return int(size)


def on_cut(d, env, D: Domain) -> bool:
    """Whether the rule leaves out the point: on a branch cut, or where a term of the cut has no value."""
    for e in d.get("off_cut_real" if D.real else "off_cut_complex", ()):
        try:
            z = value(e, env, D)
        except NoValue:
            return True
        if near(mp.im(z), 0) and mp.re(z) < TOL:
            return True
    return False


def formula_once(d, env, points, I0, D: Domain) -> bool | None:
    x, seen = d["x"], False
    for t in points:
        try:
            F = value(d["body"], env | {x: t}, D)
        except NoValue:
            continue
        if abs(F) < TOL or on_cut(d, env | {x: t}, D):
            continue
        seen = True
        PI_START.clear()
        try:
            base = value(d["result"], env | {x: t} | I0, D)
            dG = mp.diff(lambda s: value(d["result"], env | {x: s} | I0, D), t)
            inner = dict(d.get("substs") or ())
            for h, H in d["integrals"]:
                at, slope = t, 1
                if h in inner:  # the remaining integral is taken at inner[h]
                    at = value(inner[h], env | {x: t}, D)
                    slope = mp.diff(lambda s: value(inner[h], env | {x: s}, D), t)
                dG += slope * value(H, env | I0 | {x: at}, D) * (value(d["result"], env | {x: t} | I0 | {h: I0[h] + 1}, D) - base)
        except (NoValue, ZeroDivisionError):
            return False
        if abs(dG - F) > mp.mpf(10) ** -8 * abs(F):
            return False
    return True if seen else None


def radicands(e) -> list:
    """What stands under the square roots of an expression or a list of them."""
    if not isinstance(e, (tuple, list)):
        return []
    own = [e[2]] if isinstance(e, tuple) and e[:2] == ("app2", "root") else []
    return own + [u for a in e for u in radicands(a)]


def fails_at_a_zero(d, env, holes, D: Domain) -> bool:
    """Whether the result or a new integrand has no value at a zero of a radicand where the integrand
    has one, there and on both sides.  The zeros are searched between -8 and 8."""
    x = d["x"]

    def size(u, t):
        try:
            return abs(value(u, env | holes | {x: t}, D))
        except (NoValue, ZeroDivisionError):
            return mp.inf

    step = mp.mpf(1) / 16
    for u in {repr(u): u for u in radicands([d["body"], d["result"], [H for _, H in d["integrals"]]])}.values():
        if x not in names(u, {}):
            continue
        at = [size(u, k * step) for k in range(-129, 130)]
        for k in range(1, 258):
            if not (at[k] < 1 and at[k] <= at[k - 1] and at[k] <= at[k + 1]):
                continue
            lo, hi = (k - 130) * step, (k - 128) * step
            for _ in range(60):
                s, t = lo + (hi - lo) / 3, hi - (hi - lo) / 3
                lo, hi = (lo, t) if size(u, s) <= size(u, t) else (s, hi)
            t = (lo + hi) / 2
            if size(u, t) < TOL and all(size(d["body"], t + h) < mp.inf for h in (0, step / 99, -step / 99)) and any(
                    size(e, t) == mp.inf for e in [d["result"], *(H for _, H in d["integrals"])]):
                return True
    return False


def names(e, out: dict) -> dict:
    if isinstance(e, tuple):
        if e[0] == "var":
            out[e[1]] = None
        for a in e[1:]:
            names(a, out)
    elif isinstance(e, list):
        for a in e:
            names(a, out)
    return out


def bound(e, v: str) -> bool:
    """Whether v is the index of a sum in e."""
    return isinstance(e, (tuple, list)) and (
        isinstance(e, tuple) and len(e) > 2 and e[:3] == ("bind", "arith1#sum", v) or any(bound(a, v) for a in e))


def free_functions(e) -> set:
    """The free functions v(x) in an expression, a condition, or a list of them."""
    if isinstance(e, (tuple, list)):
        own = {e[1]} if isinstance(e, tuple) and len(e) > 2 and e[0] == "fn" else set()
        return own.union(*(free_functions(a) for a in e))
    return set()


def rule_data(rule: str, layout: dict, lists: tuple, rubi: bool = False) -> dict:
    """The rule as it is stated; with `rubi`, with RUBI's tests as its conditions."""
    text = st.stated_rule(layout[rule])[1]
    if "legacyId" not in text:
        text = st.stated_rule(layout[max((o for o in layout if rule.startswith(o + "_")), key=len)])[1]
    legacy = st.legacy_id(layout[rule], text)
    where, n = legacy.split(":", 1)[1].rsplit(":", 1)
    src = lists[1][(where.removesuffix(".m"), int(n))] if legacy.startswith("rubi@") else lists[0][(where, int(n))]
    if rubi or not (bases := [other for other in layout if rule.startswith(other + "_")]):
        return st.translate_rule(src[1:], legacy, None if rubi else rule)
    base = st.translate_rule(src[1:], legacy, max(bases, key=len))
    return base | lean_fields(st.stated_rule(layout[rule])[1], base["conditions"])


# The fields of a statement that the test uses, and their names in what `translate_rule` returns.
LEAN_FIELDS = {"x": "x", "body": "body", "result": "result", "integrals": "integrals", "substs": "substs",
               "conditions": "conditions", "offCutReal": "off_cut_real", "offCutComplex": "off_cut_complex"}


def lean_fields(text: str, of_base: list = ()) -> dict:
    """What the Lean statement of a variant says.  RUBI's rule, from which `translate_rule` starts, is
    another formula or has other conditions.  A statement `{ r with ... }` keeps the fields of r that
    it does not name, and `r.conditions ++ [...]` adds to the conditions of r, `of_base`."""
    tokens = re.findall(r'"[^"]*"|[()\[\],⟨⟩]|:=|[^\s()\[\],⟨⟩"]+', text)
    d = {} if re.search(r":=\s*\{", text) else {f: [] for f in ("integrals", "substs", "conditions", "off_cut_real", "off_cut_complex")}
    for i, t in enumerate(tokens[:-1]):
        if t in LEAN_FIELDS and tokens[i + 1] == ":=":
            u, j = lean_term(tokens, i + 2)
            if t == "conditions" and isinstance(u, str) and u.endswith(".conditions"):
                u = list(of_base)
            while t == "conditions" and isinstance(u, list) and tokens[j] == "++":
                first, k = [], j + 1
                if tokens[k] == "(":  # ++ (c :: more)
                    c, k = lean_term(tokens, k + 1)
                    first, k = [c], k + 1
                more, k = lean_term(tokens, k)
                u, j = [*u, *first, *more], k + bool(first)
            if t == "conditions" and isinstance(u, tuple) and tokens[j] == "::" and tokens[j + 1].endswith(".conditions.tail"):
                u = [u, *of_base[1:]]
            if t == "conditions" and not (isinstance(u, list) and all(isinstance(c, tuple) for c in u)):
                raise ValueError("the statement of a variant has conditions that this script cannot read")
            if isinstance(u, str) and t != "x":
                raise ValueError(f"the statement of a variant has {t} := {u}, which this script cannot read")
            d[LEAN_FIELDS[t]] = u
    return d


def lean_term(tokens: list, i: int) -> tuple:
    """The term that starts at token i, in the form of `translate_rule`, and the token after it."""
    closing = {"(": ")", "[": "]", "⟨": "⟩"}
    if tokens[i] == "onFunctions":  # onFunctions [⟨"cd", "name"⟩, ...] [(u, g), ...]
        _, i = lean_term(tokens, i + 1)
        pairs, i = lean_term(tokens, i)
        return [("pred", "onFunctions", "x", list(p), []) for p in pairs], i
    if tokens[i] not in closing:
        if tokens[i].startswith(".") and tokens[i] != ".pi":  # a condition: its arguments follow it
            parts, j = [tokens[i]], i + 1
            if parts[0] in (".app1", ".app2", ".const") or parts[0] == ".int" and tokens[j] != "(":
                parts.append(tokens[j])
                j += 1
            while tokens[j] in ("(", "⟨") or tokens[j].startswith('"'):
                u, j = lean_term(tokens, j)
                parts.append(u)
            return lean_node(parts), j
        return tokens[i].strip('"'), i + 1
    parts, j = [], i + 1
    while tokens[j] != closing[tokens[i]]:
        if tokens[j] == ",":
            j += 1
        elif tokens[i] == "(" and tokens[j].startswith(".") and tokens[j - 1] != ",":  # `.app2` and `.mul` in `(.app2 .mul a b)`
            parts.append(tokens[j])
            j += 1
        else:
            u, j = lean_term(tokens, j)
            parts.append(u)
    if tokens[i] == "[":
        return parts, j + 1
    return (lean_node(parts) if parts and isinstance(parts[0], str) and parts[0].startswith(".") else
            parts[0] if len(parts) == 1 else tuple(parts)), j + 1


def lean_node(parts: list) -> tuple:
    kind, rest = parts[0][1:], parts[1:]
    if kind == "const":
        return (rest[0].lstrip("."),)
    if kind == "args":
        return rest[0]
    if kind in ("head", "bind", "pred"):  # the symbol is ⟨"cd", "name"⟩
        return (kind, "#".join(rest[0]), *rest[1:])
    if kind == "int" and not isinstance(rest[0], tuple):
        return ("int", int(rest[0]))
    if kind not in ("var", "int", "app1", "app2", "pow", "fn", "or", "nint", "rat", "nrat", "defined", "eq", "ne",
                    "gt", "ge"):
        raise ValueError(f"the statement of a variant has .{kind}, which this script cannot read")
    return (kind, *(r.lstrip(".") if isinstance(r, str) else r for r in rest))


def solve(d, env, D: Domain, rng) -> None:
    """Make some of the equations u = v hold, by the value of a parameter they are linear in."""
    with many_digits():
        solve_once(d, env, D, rng)


def solve_once(d, env, D: Domain, rng) -> None:
    todo = [c for c in d["conditions"] if c[0] == "eq" and c[1] != c[2] and rng.random() >= 0.2]
    if others := [c for c in d["conditions"] if c[0] == "ne"]:
        if rng.random() < 0.3:
            todo.append(rng.choice(others))
            rng.shuffle(todo)
    make_equal(todo, env, D, rng)


def make_equal(todo: list, env, D: Domain, rng) -> None:
    for c in todo:
        vs = list(names(c, {}))
        rng.shuffle(vs)
        for v in vs:
            try:
                f = [value(c[1], env | {v: mp.mpf(k)}, D) - value(c[2], env | {v: mp.mpf(k)}, D) for k in (0, 1, 2)]
            except NoValue:
                continue
            if near(f[2] - f[1], f[1] - f[0]) and not near(f[1], f[0]):
                env[v] = -f[0] / (f[1] - f[0])
                break


def order_tests(d) -> list:
    """The conditions u > v and u ≥ v, also inside an `or`."""
    return [c for k in d["conditions"] for c in (k[1:] if k[0] == "or" else [k]) if c[0] in ("gt", "ge")]


def make_positive(c, env, D: Domain, rng) -> None:
    """Make the test u > v hold, by a parameter that u - v or 1/(u - v) is linear in."""
    goal, vs = mp.mpf(rng.randint(1, 5)) / rng.randint(1, 3), list(names(c, {}))
    rng.shuffle(vs)
    for v in vs:
        try:
            f = [value(c[1], env | {v: mp.mpf(k)}, D) - value(c[2], env | {v: mp.mpf(k)}, D) for k in (1, 2, 3)]
        except (NoValue, ZeroDivisionError):
            continue
        for g, to in ((f, goal), ([1 / u for u in f] if all(abs(u) > TOL for u in f) else [0, 0, 0], 1 / goal)):
            if near(g[2] - g[1], g[1] - g[0]) and not near(g[1], g[0]):
                env[v] = 1 + (to - g[0]) / (g[1] - g[0])
                return


def aligned(d, vs: list, D: Domain, rng) -> dict | None:
    """Parameters, not all real, that meet the conditions of a rule with tests such as u > 0."""
    tests = order_tests(d)
    for _ in range(40):
        env = {v: rng.choice((-1, 1)) * mp.mpf(rng.randint(1, 6)) / 2 * rng.choice((1, 1, mp.mpc(0, 1))) for v in vs}
        for _ in range(3):
            todo = [c for c in [*tests, *(k for k in d["conditions"] if k[0] == "eq")] if not holds(c, env, D)]
            if not todo:
                break
            if (c := rng.choice(todo))[0] == "eq":
                make_equal([c], env, D, rng)
            else:
                make_positive(c, env, D, rng)
        if any(abs(mp.im(u)) > TOL for u in env.values()) and all(holds(c, env, D) for c in d["conditions"]):
            return env
    return None


def check_aligned(d, vs: list, D: Domain, samples: int) -> tuple[int, list]:
    """The number of samples from `aligned`, and those in which the formula fails."""
    rng, count, wrong, stop = random.Random(3), 0, [], time.monotonic() + RULE_SECONDS
    for _ in range(samples if order_tests(d) else 0):
        if time.monotonic() > stop:
            break
        with contextlib.suppress(NotComputed), time_limit(VALUE_SECONDS):
            with many_digits():
                env = aligned(d, vs, D, rng)
            if env is None:
                continue
            points = [mp.mpc(rng.uniform(-3, 3), rng.uniform(-1.5, 1.5)) for _ in range(6)]
            values = {h: rng.choice((-1, 1)) * mp.mpf(rng.randint(1, 20)) / 7 for h, _ in d["integrals"]}
            ok = formula(d, env, points, values, D)
            count += ok is not None
            if ok is False:
                wrong.append({v: mp.nstr(u, 4) for v, u in env.items()})
    return count, wrong


def outcome(d, env, points, holes, D: Domain) -> str:
    """"holds", "fails", "has no value" (the result or a remaining integrand, where the integrand has
    one), or "" (no integrand)."""
    out = set()
    for t in points:
        ok = formula(d, env, [t], holes, D)
        if ok is None:
            continue
        try:
            I0 = env | {d["x"]: t} | holes
            for h, H in d["integrals"]:
                value(H, I0 | {d["x"]: value(dict(d.get("substs") or ()).get(h, ("var", d["x"])), I0, D)}, D)
            value(d["result"], I0, D)
            out.add("holds" if ok else "fails")
        except (NoValue, ZeroDivisionError):
            out.add("has no value")
    return next((o for o in ("fails", "has no value", "holds") if o in out), "")


def check_added(rule: str, d: dict, rubi: dict, D: Domain, claims: dict, points: list, vs: list, holes: set) -> bool:
    """Test the rows "added" of a rule in one domain; whether a claim is wrong."""
    bad = False
    for (test, text), c in d["marked"].items():
        claim = claims.get(text)
        if test != "added" or claim in (None, "-", "not examined"):
            continue
        rng, found, base = random.Random(2), {}, None
        stop = time.monotonic() + RULE_SECONDS
        tests = [k for k in rubi["conditions"] + d["conditions"] if k != c]
        marked = [k for (what, _), k in d["marked"].items() if what == "added"]
        # A root is missing if what stands under it is negative, or has no value itself.
        under = c[1][2] if c[0] in ("ne", "defined") and c[1][:2] == ("app2", "root") else None
        zero = c[1][1] if c[0] == "defined" and c[1][0] == "pow" else None
        # An equation can be one side of an `or`.
        equations = [k for k in tests if k[0] == "eq"] + [
            x for k in tests if k[0] == "or" for x in k[1:] if x[0] == "eq"]
        # First the parameters of this condition, then the others.
        own = set(names(c, {}))
        early = [k for k in tests if set(names(k, {})) <= own]
        pool, ones = POOL if D.real else POOL + COMPLEX, [k for k in equations if k in early]
        for n in range(60000):
            if n == 20000 and not found:  # the other added conditions may imply this one
                tests = [k for k in tests if k not in marked]
                early = [k for k in early if k not in marked]
            if sum(found.values()) >= (12 if set(found) != {"holds"} else 60):
                break
            if n % 20 == 0 or not base:
                base = {v: rng.choice(pool) for v in own}
                with many_digits():
                    make_equal([("eq", under, ("int", -rng.randint(1, 5)))] if under and rng.random() < 0.5 else
                               [("eq", zero, ("int", 0))] if zero and rng.random() < 0.5 else
                               [k for k in ones if rng.random() < 0.7]
                               + [("eq", *c[1:])] * (c[0] in ("ne", "gt", "ge") and rng.random() < 0.6), base, D, rng)
                    if holds(c, base, D) or not all(holds(k, base, D) for k in early):
                        base = None
                        continue
            some_pool = pool if n % 2 else POOL  # real parameters too: they meet the tests more often
            env = {v: rng.choice(some_pool) for v in vs} | base
            with many_digits():
                make_equal([k for k in equations if rng.random() < 0.7], env, D, rng)
                if holds(c, env, D) or not all(holds(k, env, D) for k in tests):
                    continue
            if time.monotonic() > stop:
                break
            with contextlib.suppress(NotComputed), time_limit(VALUE_SECONDS):
                if o := outcome(d, env, points, {h: mp.mpf(rng.randint(1, 20)) / 7 for h in holes}, D):
                    found[o] = found.get(o, 0) + 1
                    last = env
        some = {"can fail": "fails", "can have no value": "has no value"}.get(claim)
        ok = found and (some in found and set(found) <= {some, "holds"} if some else set(found) == {claim})
        print(f"  without {text}: " + (", ".join(f"{o} in {n}" for o, n in found.items()) or "no sample") +
              ("" if ok else f"; WRONG or not confirmed: claimed {claim!r}") +
              ("" if ok or not found else f", e.g. { {v: mp.nstr(u, 4) for v, u in last.items()} }"))
        bad |= not ok
    return bad


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("rules", nargs="*")
    ap.add_argument("--samples", type=int, default=400)
    ap.add_argument("--no-self-test", action="store_true")
    ap.add_argument("--digits", type=int, default=120, help="digits of the second evaluation, at least 120")
    a = ap.parse_args()
    if a.digits < 120:
        ap.error("--digits must be at least 120")
    global DIGITS
    DIGITS = a.digits
    layout = {c[0]: c for c in (l.rstrip("\n").split("\t") for l in (
        st.ROOT / "data" / "layout-v2.tsv").read_text(encoding="utf-8").splitlines()) if len(c) > 4}
    lists = tuple(st.load_tsv_index(st.ROOT / "data" / f) for f in ("rubi-rules.tsv", "rubi-release-rules.tsv"))
    bad = 0
    todo = [(rule, SELF_TEST[rule], ("proved", None)) for rule in SELF_TEST]
    todo += [(rule, [("ne", c[1], c[2])], ("must fail", "must fail")) for rule, c in MUST_FAIL.items()]
    todo += [(rule, [("ne", c[1], c[2])], (None, "must be found")) for rule, c in MUST_BE_FOUND.items()]
    todo = [] if a.no_self_test else todo
    todo += [(rule, [], next((r[2:4] for r in st.RANGES.get(rule, ()) if r[0] == "*"), ("-", "-"))) for rule in a.rules or st.RANGES]
    for rule, extra, claims in todo:
        d = rule_data(rule, layout, lists)
        must_fail = claims[0] == "must fail"
        if must_fail and MUST_FAIL[rule] not in d["conditions"]:
            raise ValueError(f"{rule} no longer has the condition of MUST_FAIL")
        must_find = claims[1] == "must be found"
        if must_find and MUST_BE_FOUND[rule] not in d["conditions"]:
            raise ValueError(f"{rule} no longer has the condition of MUST_BE_FOUND")
        kept = [c for c in d["conditions"] if not (must_fail and c == MUST_FAIL[rule] or must_find and c == MUST_BE_FOUND[rule])]
        d = d | {"conditions": [*kept, *extra]}
        used = [d["body"], d["result"], *[list(c) for c in d["conditions"]], *[H for _, H in d["integrals"]]]
        holes = {h for h, _ in d["integrals"]}
        fixed = constants(used, d["x"])
        if fs := {f for f in free_functions(used) if f + "()" not in fixed}:
            print(f"{rule}: not tested, the functions {', '.join(sorted(fs))} are free; claimed {claims[0]}, {claims[1]}")
            bad += "exact" in claims
            continue
        vs = [v for v in names([u if isinstance(u, tuple) else list(u) for u in used], {}) if v != d["x"] and v not in holes]
        vs = [v for v in vs if not bound(used, v)] + list(fixed)
        for D, claim in zip((Domain("real"), Domain("complex")), claims):
            if claim is None:
                continue
            made, failed = (0, []) if D.real or must_fail else check_aligned(d, vs, D, a.samples)
            if must_find:
                print(f"{rule} {D.name}: {len(failed)} of {made} samples with parameters that are not real fail; "
                      + ("found, as it must be" if failed else "WRONG: this script does not find the failure"))
                bad += not failed
                continue
            rng, count = random.Random(1), {"ok": 0, "outside": 0}
            wrong, wider, skipped, stop = [], [], 0, time.monotonic() + RULE_SECONDS
            pool = POOL if D.real else POOL + COMPLEX
            points = [mp.mpf(s) for s in POINTS] + ([] if D.real else [mp.mpc("0.4", "0.9")])
            more = [mp.mpf(rng.uniform(-12.4, 12.4)) for _ in range(MORE_POINTS)]
            for _ in range(a.samples):
                env = {v: rng.choice(pool) for v in vs}
                solve(d, env, D, rng)
                values = {h: rng.choice((-1, 1)) * mp.mpf(rng.randint(1, 20)) / 7 for h, _ in d["integrals"]}
                if time.monotonic() > stop:
                    print("  stopped early: the functions take long to compute")
                    break
                try:
                    with time_limit(VALUE_SECONDS):
                        ok = formula(d, env, points, values, D)
                except NotComputed:
                    skipped += 1
                    continue
                if ok is None:
                    continue
                inside = all(holds(c, env, D) for c in d["conditions"])
                if inside != ok:
                    with many_digits():
                        inside = all(holds(c, env, D) for c in d["conditions"])
                if ok and not inside and not must_fail:
                    with contextlib.suppress(NotComputed), time_limit(VALUE_SECONDS):
                        ok = formula(d, env, more, values, D) is not False and not (
                            D.real and fails_at_a_zero(d, env, values, D))
                count["ok" if inside else "outside"] += 1
                if must_fail:
                    if inside and ok:
                        wider.append({v: mp.nstr(u, 4) for v, u in env.items()})
                    continue
                if inside != ok:
                    (wrong if inside else wider).append({v: mp.nstr(u, 4) for v, u in env.items()})
            print(f"{rule} {D.name}: {count['ok']} samples inside, {count['outside']} outside; claimed {claim}")
            if made or failed:
                print(f"  {made} more samples inside with parameters that are not real")
            if failed:
                print(f"  {'fails inside' if claim == '-' else 'WRONG: fails inside'} ({len(failed)}): {failed[0]}")
                bad += claim != "-"
            if skipped:
                print(f"  {skipped} samples left out: a function was not computed")
            untested = claim == "exact" and not count["outside"] and bool(d["conditions"])
            if untested:
                print("  WRONG: claimed exact, but no sample is outside the condition")
            elif claim == st.NO_SAMPLE and count["outside"]:
                print("  there are samples outside the condition")
            elif not d["conditions"]:
                print("  the statement has no condition")
            elif claim == "exact" and count["outside"] < FEW:
                print(f"  hardly tested: only {count['outside']} samples outside")
            for text, found in (("WRONG: fails inside", wrong),
                                ("WRONG: this script accepts a false formula" if must_fail else
                                 "WRONG: holds outside" if claim == "exact" else "holds outside", wider)):
                if claim == "-":
                    text = text.replace("WRONG: fails inside", "fails inside, or has no value there; not proved in this domain")
                if found:
                    print(f"  {text} ({len(found)}): {found[0]}")
            bad += bool(wrong and claim != "-") + (claim in ("exact", "must fail") and bool(wider))
            bad += (must_fail and not count["ok"]) + untested
            if rule in st.RANGES and not must_fail and d.get("marked"):
                rows = {r[1]: r[2 if D.real else 3] for r in st.RANGES[rule] if r[0] == "added"}
                bad += check_added(rule, d, rule_data(rule, layout, lists, True), D, rows, points, vs, holes)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
