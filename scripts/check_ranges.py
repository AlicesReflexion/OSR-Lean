#!/usr/bin/env python3
"""Test the ranges of data/condition-ranges.tsv with numbers.

    python3 scripts/check_ranges.py [RULE_ID ...] [--samples N]

For each rule and each domain, random small parameter values are drawn.  At a few points x where
the integrand has a value, the derivative of the result, with the integrands in place of the
integrals that remain, is compared with the integrand.  The formula fails if they differ or if the
result or a new integrand has no value; "has a value" is the rule of OSR/Interp.lean.

A condition is wrong if the formula fails although all conditions hold, and a range is not exact if
the formula holds although a condition fails (and the integrand is not 0).  Both are printed with
the values.  A sample counts as a failure only if it also fails with many more digits: a value that is
small but not 0, such as a high power of a large base in a denominator, must not be read as 0.
This is a test with samples, not a proof.  It needs mpmath.

Too few points x can make an exact range look sufficient only, so a sample that seems to hold outside
the conditions is tested at more points.  Inside the conditions the few points are enough, since
there the rule is proved.

The integrals that remain get random values that are not 0, new ones in each sample.  The result is
linear in them, so a coefficient that contains x adds its derivative times such a value: a formula
with a wrong coefficient of this kind fails here, although it would pass with the value 0.

A rule with free functions such as v(x) is not tested, and the script says so; it must not be claimed
exact by samples.

Two rules that Lean proves over ℝ (SELF_TEST) are always run first, as a test of this script, and
then a rule without the condition it needs (MUST_FAIL), whose formula must fail in every sample.
"""
from __future__ import annotations

import argparse
import contextlib
import pathlib
import random
import re
import sys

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
# Points x on both sides of 0, and in several half periods of sin and cos.
POINTS = ("0.37", "1.71", "-0.63", "2.6", "-2.3", "4.4", "-7.1")
# Where the formula seems to hold outside the conditions, this many more points between -12.4 and
# 12.4 are used: a few points can miss a combination of the signs of sin and cos.
MORE_POINTS = 32
# A range claimed exact with fewer samples than this outside it is reported as hardly tested.
FEW = 10


@contextlib.contextmanager
def many_digits():
    global TOL
    old = TOL
    with mp.workdps(120):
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


def slit(u) -> bool:
    return mp.re(u) > TOL or abs(mp.im(u)) > TOL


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
                                                    "arctanh": mp.atanh}
# Where the inverse functions have a value, over ℝ and over ℂ, as in OSR/Interp.lean.
INVERSE = {"arcsin": (lambda u: abs(u) <= 1, lambda u: slit(1 - u ** 2)),
           "arccos": (lambda u: abs(u) <= 1, lambda u: slit(1 - u ** 2)),
           "arcsinh": (lambda u: True, lambda u: slit(u ** 2 + 1)),
           "arccosh": (lambda u: u >= 1, lambda u: slit(u - 1)),
           "arctanh": (lambda u: abs(u) < 1, lambda u: slit(1 + u) and slit(1 - u)),
           "arctan": (lambda u: True, lambda u: not near(u, 1j) and not near(u, -1j))}
HEADS = {"Erf": mp.erf, "Erfi": mp.erfi, "ProductLog": mp.lambertw,
         "EllipticF": mp.ellipf, "EllipticE": lambda *a: mp.ellipe(*a), "AppellF1": mp.appellf1,
         "Hypergeometric2F1": mp.hyp2f1, "EllipticPi": lambda *a: mp.ellippi(*a)}


def value(e, env, D: Domain):
    k = e[0]
    if k == "var":
        return env[e[1]]
    if k == "int":
        return mp.mpf(e[1])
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
        if name == "ProductLog" and abs(mp.im(args[0])) < TOL and mp.re(args[0]) <= -mp.exp(-1):
            raise NoValue
        return HEADS[name](*args)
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
            "rat": lambda: True, "nrat": lambda: False, "defined": lambda: True}[c[0]]()


def formula(d, env, points, holes, D: Domain) -> bool | None:
    """Whether the formula holds at the points; None if the integrand has no value there or is 0.
    `holes` has the values of the integrals that remain."""
    ok = formula_once(d, env, points, holes, D)
    if ok is False:
        with many_digits():
            ok = formula_once(d, env, points, holes, D)
    return ok


def formula_once(d, env, points, I0, D: Domain) -> bool | None:
    x, seen = d["x"], False
    for t in points:
        try:
            F = value(d["body"], env | {x: t}, D)
        except NoValue:
            continue
        if abs(F) < TOL:
            continue
        seen = True
        try:
            dG = mp.diff(lambda s: value(d["result"], env | {x: s} | I0, D), t)
            base = value(d["result"], env | {x: t} | I0, D)
            for h, H in d["integrals"]:
                dG += value(H, env | {x: t}, D) * (value(d["result"], env | {x: t} | I0 | {h: I0[h] + 1}, D) - base)
        except (NoValue, ZeroDivisionError):
            return False
        if abs(dG - F) > mp.mpf(10) ** -8 * abs(F):
            return False
    return True if seen else None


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


def free_functions(e) -> set:
    """The free functions v(x) in an expression, a condition, or a list of them."""
    if isinstance(e, (tuple, list)):
        own = {e[1]} if isinstance(e, tuple) and len(e) > 2 and e[0] == "fn" else set()
        return own.union(*(free_functions(a) for a in e))
    return set()


def rule_data(rule: str, layout: dict, lists: tuple) -> dict:
    text = st.stated_rule(layout[rule])[1]
    if "legacyId" not in text:
        text = st.stated_rule(layout[rule.removesuffix("_nondegenerate")])[1]
    legacy = re.search(r'legacyId := some "([^"]*)"', text)[1]
    where, n = legacy.split(":", 1)[1].rsplit(":", 1)
    src = lists[1][(where.removesuffix(".m"), int(n))] if legacy.startswith("rubi@") else lists[0][(where, int(n))]
    return st.translate_rule(src[1:], legacy, rule)


def solve(d, env, D: Domain, rng) -> None:
    """Make some of the equations u = v hold, by the value of a parameter they are linear in."""
    with many_digits():
        solve_once(d, env, D, rng)


def solve_once(d, env, D: Domain, rng) -> None:
    for c in d["conditions"]:
        if c[0] != "eq" or c[1] == c[2] or rng.random() < 0.2:
            continue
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


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("rules", nargs="*")
    ap.add_argument("--samples", type=int, default=400)
    a = ap.parse_args()
    layout = {c[0]: c for c in (l.rstrip("\n").split("\t") for l in (
        st.ROOT / "data" / "layout-v2.tsv").read_text(encoding="utf-8").splitlines()) if len(c) > 4}
    lists = tuple(st.load_tsv_index(st.ROOT / "data" / f) for f in ("rubi-rules.tsv", "rubi-release-rules.tsv"))
    bad = 0
    todo = [(rule, SELF_TEST[rule], ("proved", None)) for rule in SELF_TEST]
    todo += [(rule, [("ne", c[1], c[2])], ("must fail", "must fail")) for rule, c in MUST_FAIL.items()]
    todo += [(rule, [], next((r[2:4] for r in st.RANGES[rule] if r[0] == "*"), ("-", "-"))) for rule in a.rules or st.RANGES]
    for rule, extra, claims in todo:
        d = rule_data(rule, layout, lists)
        must_fail = claims[0] == "must fail"
        if must_fail and MUST_FAIL[rule] not in d["conditions"]:
            raise ValueError(f"{rule} no longer has the condition of MUST_FAIL")
        kept = [c for c in d["conditions"] if not (must_fail and c == MUST_FAIL[rule])]
        d = d | {"conditions": [*kept, *extra]}
        used = [d["body"], d["result"], *[list(c) for c in d["conditions"]], *[H for _, H in d["integrals"]]]
        holes = {h for h, _ in d["integrals"]}
        if fs := free_functions(used):
            print(f"{rule}: not tested, the functions {', '.join(sorted(fs))} are free; claimed {claims[0]}, {claims[1]}")
            bad += "exact" in claims
            continue
        vs = [v for v in names([u if isinstance(u, tuple) else list(u) for u in used], {}) if v != d["x"] and v not in holes]
        for D, claim in zip((Domain("real"), Domain("complex")), claims):
            if claim is None:
                continue
            rng, count = random.Random(1), {"ok": 0, "outside": 0}
            wrong, wider = [], []
            pool = [mp.mpf(k) / 2 for k in (-6, -4, -3, -2, -2, -1, 0, 0, 1, 2, 2, 3, 4, 4, 5, 6)]
            if not D.real:
                pool += [mp.mpc(p, q) for p in (-1, 0, 1, 2) for q in (-1, 1, 0.5)]
            points = [mp.mpf(s) for s in POINTS] + ([] if D.real else [mp.mpc("0.4", "0.9")])
            more = [mp.mpf(rng.uniform(-12.4, 12.4)) for _ in range(MORE_POINTS)]
            for _ in range(a.samples):
                env = {v: rng.choice(pool) for v in vs}
                solve(d, env, D, rng)
                values = {h: rng.choice((-1, 1)) * mp.mpf(rng.randint(1, 20)) / 7 for h, _ in d["integrals"]}
                ok = formula(d, env, points, values, D)
                if ok is None:
                    continue
                inside = all(holds(c, env, D) for c in d["conditions"])
                if inside != ok:
                    with many_digits():
                        inside = all(holds(c, env, D) for c in d["conditions"])
                if ok and not inside and not must_fail:
                    ok = formula(d, env, more, values, D) is not False
                count["ok" if inside else "outside"] += 1
                if must_fail:
                    if inside and ok:
                        wider.append({v: mp.nstr(u, 4) for v, u in env.items()})
                    continue
                if inside != ok:
                    (wrong if inside else wider).append({v: mp.nstr(u, 4) for v, u in env.items()})
            print(f"{rule} {D.name}: {count['ok']} samples inside, {count['outside']} outside; claimed {claim}")
            if claim == "exact" and count["outside"] < FEW:
                print(f"  hardly tested: only {count['outside']} samples outside")
            for text, found in (("WRONG: fails inside", wrong),
                                ("WRONG: this script accepts a false formula" if must_fail else "holds outside", wider)):
                if found:
                    print(f"  {text} ({len(found)}): {found[0]}")
            bad += bool(wrong) + (claim in ("exact", "must fail") and bool(wider))
            bad += must_fail and not count["ok"]
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
