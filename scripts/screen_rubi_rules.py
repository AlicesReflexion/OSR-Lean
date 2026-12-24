#!/usr/bin/env python3
"""Numeric screen of the mechanically stated Rubi rules.

For each rule of the Integration export whose findings mark it as stated by
`scripts/state_rubi_rules.py`, sample parameter values that satisfy its
conditions and points `x` where the integrand is defined, and compare the
derivative of the result with the integrand, in each domain:

* ℝ: real parameters and points; `ln` needs a positive argument, a power with
  a non-integer exponent a positive base (`fractional_powers/1`), `root(u, 2)`
  a nonnegative radicand, and so on;
* ℂ: complex points (and complex parameters where no order condition applies),
  principal branches.

A residual integral `int(λx. H)(g)` is a free value `Φ` with `Φ' = H`: the
derivative of the result is its partial derivative in `x` plus, for each
hole, its partial derivative in the hole times `H(g(x)) g'(x)`, which is what
the statement asserts for every choice of antiderivatives.

Derivatives are central differences with Richardson extrapolation in double
precision (Python's `cmath`; no dependencies), so the screen only ranks work.
Its verdicts are never statuses: a rule is "likely false" when a sampled point
satisfying the conditions has a clear mismatch or leaves the result (or a
residual integrand) undefined where the integrand is defined, "likely true"
when every checked point matches, and "undetermined" otherwise.

    python3 scripts/screen_rubi_rules.py [EXPORT_DIR] [--out DIR] [--seed N]

Writes `screen.json` (one verdict per rule and domain, with the witness) and
`likely-false.txt`, `likely-true.txt` to DIR (default: EXPORT_DIR/screen).
Deterministic for a given seed.
"""

from __future__ import annotations

import argparse
import cmath
import json
import math
import pathlib
import random
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent
MARKER = "stated: transcribed mechanically by scripts/state_rubi_rules.py"


class Undef(Exception):
    pass


# ---------------------------------------------------------------- terms

def parse(om):
    """OpenMath JSON -> tuple tree: ('v', n) ('i', k) ('pi',) ('op', name, args) ('hole', H, g)."""
    k = om["kind"]
    if k == "OMV":
        return ("v", om["name"])
    if k == "OMI":
        return ("i", int(om["integer"]))
    if k == "OMS":
        if om["name"] == "pi":
            return ("pi",)
        raise ValueError(om)
    if k == "OMA":
        ap = om["applicant"]
        if ap["kind"] == "OMA":  # int(λx. H)(g)
            if ap["applicant"]["name"] != "int":
                raise ValueError(om)
            lam = ap["arguments"][0]
            return ("hole", parse(lam["object"]), parse(om["arguments"][0]))
        return ("op", ap["name"], [parse(a) for a in om["arguments"]])
    raise ValueError(om)


def tree_vars(t, out):
    if t[0] == "v":
        out.add(t[1])
    elif t[0] == "op":
        for a in t[2]:
            tree_vars(a, out)
    elif t[0] == "hole":
        tree_vars(t[2], out)
    return out


EPS = 1e-9


def is_int(z) -> bool:
    return abs(z.imag) < 1e-12 and abs(z.real - round(z.real)) < 1e-9


def is_real(z) -> bool:
    return abs(z.imag) <= 1e-12 * max(1.0, abs(z.real))


def ev(t, env, real: bool, holes=None):
    """Value of t (complex). Raises Undef outside the domain of definition."""
    k = t[0]
    if k == "v":
        return env[t[1]]
    if k == "i":
        return complex(t[1])
    if k == "pi":
        return complex(math.pi)
    if k == "hole":
        return holes[id(t)]
    name, args = t[1], t[2]
    xs = [ev(a, env, real, holes) for a in args]
    if real:
        for v in xs:
            if not is_real(v):
                raise Undef("non-real value")
        xs = [complex(v.real, 0.0) for v in xs]
    a = xs[0]
    try:
        if name == "plus":
            return a + xs[1]
        if name == "minus":
            return a - xs[1]
        if name == "times":
            return a * xs[1]
        if name == "divide":
            if abs(xs[1]) < 1e-300:
                raise Undef("division by zero")
            return a / xs[1]
        if name == "unary_minus":
            return -a
        if name == "power":
            p = xs[1]
            if is_int(p):
                n = int(round(p.real))
                if n < 0 and abs(a) < 1e-300:
                    raise Undef("zero to a negative power")
                if abs(n) > 400:
                    raise Undef("huge power")
                return a ** n
            if real:
                if a.real <= 0:
                    raise Undef("non-positive base")
                return complex(math.exp(p.real * math.log(a.real)), 0.0)
            if abs(a.imag) < 1e-300 and a.real <= 0:
                raise Undef("base on the cut")
            return cmath.exp(p * cmath.log(a))
        if name == "root":
            if real:
                if a.real < 0:
                    raise Undef("negative radicand")
                return complex(math.sqrt(a.real), 0.0)
            if abs(a.imag) < 1e-300 and a.real < 0:
                raise Undef("radicand on the cut")
            return cmath.sqrt(a)
        if name == "ln":
            if real:
                if a.real <= 0:
                    raise Undef("log of a non-positive number")
                return complex(math.log(a.real), 0.0)
            if abs(a) < 1e-300:
                raise Undef("log of zero")
            return cmath.log(a)
        if name == "exp":
            return cmath.exp(a)
        if name in ("sin", "cos", "sinh", "cosh"):
            return getattr(cmath, name)(a)
        if name == "tan":
            c = cmath.cos(a)
            if abs(c) < 1e-300:
                raise Undef("pole")
            return cmath.sin(a) / c
        if name == "tanh":
            c = cmath.cosh(a)
            if abs(c) < 1e-300:
                raise Undef("pole")
            return cmath.sinh(a) / c
        recip = {"cot": (cmath.sin, cmath.cos), "sec": (cmath.cos, None), "csc": (cmath.sin, None),
                 "coth": (cmath.sinh, cmath.cosh), "sech": (cmath.cosh, None), "csch": (cmath.sinh, None)}
        if name in recip:
            den, num = recip[name]
            d = den(a)
            if abs(d) < 1e-300:
                raise Undef("pole")
            return (num(a) if num else 1) / d
        if name == "arctan":
            if not real and abs(a * a + 1) < 1e-300:
                raise Undef("branch point")
            return cmath.atan(a)
        if name == "arcsinh":
            return cmath.asinh(a)
        if name in ("arcsin", "arccos"):
            if real and abs(a.real) > 1:
                raise Undef("outside [-1, 1]")
            return getattr(cmath, "asin" if name == "arcsin" else "acos")(a)
        if name == "arctanh":
            if real and abs(a.real) >= 1:
                raise Undef("outside (-1, 1)")
            if abs(a * a - 1) < 1e-300:
                raise Undef("branch point")
            return cmath.atanh(a)
        if name == "arccosh":
            if real and a.real < 1:
                raise Undef("below 1")
            if not real and a.imag == 0 and a.real <= 1:
                raise Undef("on the branch cut")
            return cmath.acosh(a)
        if name == "abs":
            return complex(abs(a), 0.0)
    except (OverflowError, ZeroDivisionError, ValueError) as e:
        raise Undef(str(e))
    raise ValueError(name)


def exact(t, env_exact):
    """Exact rational value, or None."""
    k = t[0]
    if k == "v":
        return env_exact.get(t[1])
    if k == "i":
        return Fraction(t[1])
    if k != "op":
        return None
    xs = [exact(a, env_exact) for a in t[2]]
    if any(v is None for v in xs):
        return None
    n = t[1]
    try:
        if n == "plus":
            return xs[0] + xs[1]
        if n == "minus":
            return xs[0] - xs[1]
        if n == "times":
            return xs[0] * xs[1]
        if n == "divide":
            return xs[0] / xs[1]
        if n == "unary_minus":
            return -xs[0]
        if n == "power" and xs[1].denominator == 1 and abs(xs[1]) < 60:
            return xs[0] ** int(xs[1])
    except ZeroDivisionError:
        return None
    return None


def cond_holds(c, env, env_exact, real: bool) -> bool:
    k, args = c[1], c[2]
    if k == "or":
        return cond_holds(args[0], env, env_exact, real) or cond_holds(args[1], env, env_exact, real)
    try:
        if k == "in" or k == "notin":
            v = ev(args[0], env, real)
            setname = args[1]
            if setname[0] == "pi":
                raise ValueError
            if k == "notin":
                return not is_int(v)
            return is_int(v)
        vs = [ev(a, env, real) for a in args]
    except Undef:
        return False
    if k == "defined":
        return True
    a, b = vs
    if k == "neq":
        return abs(a - b) > EPS * max(1.0, abs(a), abs(b))
    if k == "eq":
        return abs(a - b) <= EPS * max(1.0, abs(a), abs(b))
    if k in ("gt", "geq"):
        if not (is_real(a) and is_real(b)):
            return k == "geq" and abs(a - b) <= EPS
        if k == "gt":
            return a.real > b.real + EPS
        return a.real >= b.real - EPS
    raise ValueError(k)


def parse_cond(om):
    ap = om["applicant"]["name"]
    args = om["arguments"]
    if ap == "or":
        return ("c", "or", [parse_cond(args[0]), parse_cond(args[1])])
    if ap in ("in", "notin"):
        set_name = args[1]["name"]
        kind = {("in", "Z"): "in", ("notin", "Z"): "notin", ("in", "Q"): "rat"}[(ap, set_name)]
        return ("c", kind, [parse(args[0]), ("set", set_name)])
    return ("c", ap, [parse(a) for a in args])


def cond_holds2(c, env, env_exact, real):
    if c[1] == "rat":
        q = exact(c[2][0], env_exact)
        try:
            ev(c[2][0], env, real)
        except Undef:
            return False
        return q is not None
    if c[1] == "or":
        return cond_holds2(c[2][0], env, env_exact, real) or cond_holds2(c[2][1], env, env_exact, real)
    return cond_holds(c, env, env_exact, real)


# --------------------------------------------------------------- sampling

POOL = [Fraction(n) for n in (-3, -2, -1, 0, 1, 2, 3)] + [
    Fraction(n, d) for n, d in ((1, 2), (-1, 2), (3, 2), (-3, 2), (1, 3), (-1, 3), (2, 3), (5, 2), (-5, 2))]


SPECIAL = [Fraction(0), Fraction(0), Fraction(1), Fraction(-1), Fraction(2), Fraction(-2)]


def solve_eq(c, var, env, real, rng):
    """Newton/secant for one variable of an eq condition a = b."""
    a, b = c[2]

    def f(z):
        e = dict(env)
        e[var] = z
        return ev(a, e, real) - ev(b, e, real)
    for start in ([0.7, 1.3, -0.6, 2.1] if real else [0.7 + 0.2j, -0.5 + 0.9j, 1.4 - 0.3j]):
        z0, z1 = complex(start), complex(start) * 1.01 + 0.01
        try:
            f0, f1 = f(z0), f(z1)
            for _ in range(60):
                if abs(f1 - f0) < 1e-300:
                    break
                z2 = z1 - f1 * (z1 - z0) / (f1 - f0)
                if real:
                    z2 = complex(z2.real, 0.0)
                z0, f0, z1 = z1, f1, z2
                f1 = f(z1)
                if abs(f1) < 1e-13 * max(1.0, abs(z1)):
                    return z1
        except Undef:
            continue
    return None


def numeric_vars(conds):
    """Variables in order conditions or integrality conditions (kept real)."""
    out = set()
    for c in conds:
        if c[1] == "or":
            out |= numeric_vars(c[2])
        elif c[1] in ("gt", "geq", "in", "notin", "rat"):
            tree_vars(c[2][0], out)
            if c[1] in ("gt", "geq"):
                tree_vars(c[2][1], out)
    return out


def sample_params(params, conds, real, rng):
    keep_real = numeric_vars(conds)
    for _ in range(400):
        env, env_exact = {}, {}
        for p in params:
            r = rng.random()
            if r < 0.3:
                # degenerate values, where missing side conditions show
                q = rng.choice(SPECIAL)
                env[p], env_exact[p] = complex(float(q)), q
            elif r < 0.75:
                q = rng.choice(POOL)
                env[p], env_exact[p] = complex(float(q)), q
            elif real or p in keep_real:
                env[p] = complex(rng.uniform(-2.5, 2.5))
            else:
                env[p] = complex(rng.uniform(-2, 2), rng.uniform(-2, 2))
        # solve equations one variable at a time
        ok = True
        fixed = set()
        for c in conds:
            if c[1] != "eq":
                continue
            if cond_holds(c, env, env_exact, real):
                continue
            vs = sorted(tree_vars(c[2][0], set()) | tree_vars(c[2][1], set()))
            vs = [v for v in vs if v in env and v not in fixed]
            rng.shuffle(vs)
            done = False
            for v in vs:
                z = solve_eq(c, v, env, real or v in keep_real, rng)
                if z is not None:
                    env[v] = z
                    env_exact.pop(v, None)
                    # snap to a nearby simple rational (roots of even multiplicity
                    # converge slowly), if the equation still holds there
                    if abs(z.imag) < 1e-6:
                        q = Fraction(z.real).limit_denominator(12)
                        if abs(float(q) - z.real) < 1e-5:
                            old = env[v]
                            env[v], env_exact[v] = complex(float(q)), q
                            if not cond_holds(c, env, env_exact, real):
                                env[v] = old
                                env_exact.pop(v, None)
                    fixed.add(v)
                    done = True
                    break
            if not done:
                ok = False
                break
        if ok and all(cond_holds2(c, env, env_exact, real) for c in conds):
            return env
    return None


# ----------------------------------------------------------------- check

def deriv(f, t, h):
    d1 = (f(t + h) - f(t - h)) / (2 * h)
    d2 = (f(t + h / 2) - f(t - h / 2)) / h
    return (4 * d2 - d1) / 3


def holes_of(t, out):
    if t[0] == "hole":
        out.append(t)
        holes_of(t[2], out)
    elif t[0] == "op":
        for a in t[2]:
            holes_of(a, out)
    return out


def check_point(F, G, holes, env, x, t, real):
    """None if the point is not usable; else (ok, detail)."""
    h = 1e-3 * max(1.0, abs(t))

    def at(e, v):
        e = dict(e)
        e[x] = v
        return e
    # integrand defined on a neighbourhood (sampled)
    try:
        Ft = ev(F, at(env, t), real)
        for s in (h, -h, 2 * h, -2 * h):
            ev(F, at(env, t + s), real)
    except Undef:
        return None
    base = {id(hl): complex(0.37 + 0.11 * i, 0.0) for i, hl in enumerate(holes)}
    # residual integrands and substitution points
    try:
        hvals = []
        for hl in holes:
            g = lambda v, hl=hl: ev(hl[2], at(env, v), real)  # noqa: E731
            gt = g(t)
            Hg = ev(hl[1], at(env, gt), real)
            for s in (h, -h):
                ev(hl[1], at(env, g(t + s)), real)
            hvals.append(Hg * deriv(g, t, h))
    except Undef as e:
        return (False, f"a residual integrand is undefined ({e})")
    try:
        G0 = lambda v: ev(G, at(env, v), real, base)  # noqa: E731
        G0(t)
        dG = deriv(G0, t, h)
        for i, hl in enumerate(holes):
            def Gi(s, i=i, hl=hl):
                b = dict(base)
                b[id(hl)] = base[id(hl)] + s
                return ev(G, at(env, t), real, b)
            dG += deriv(Gi, 0.0, 1e-3) * hvals[i]
    except Undef as e:
        return (False, f"the result is undefined ({e})")
    scale = max(1.0, abs(Ft), abs(dG))
    err = abs(dG - Ft) / scale
    if err < 1e-6:
        return (True, "")
    if err > 1e-3:
        return (False, f"derivative of the result {dG:.6g} differs from the integrand {Ft:.6g}")
    return None


def near_zero(e, env, real) -> bool:
    """An excluded expression is 0 or undefined at the point."""
    try:
        return abs(ev(e, env, real)) < 1e-9
    except Undef:
        return True


def on_cut(e, env, real) -> bool:
    """The expression is undefined, 0, or a negative real number at the point."""
    try:
        v = complex(ev(e, env, real))
    except Undef:
        return True
    return v.real < 1e-9 and abs(v.imag) < 1e-9


def screen_rule(rule, real, rng, points=10):
    lam = rule["pattern"]["arguments"][0]
    x = lam["variables"][0]["name"]
    F = parse(lam["object"])
    G = parse(rule["replacement"]["object"])
    holes = holes_of(G, [])
    # excluded points: the rule claims nothing where one of these is 0
    away = [parse(c["arguments"][0]["object"]) for c in rule.get("conditions", [])
            if c["applicant"]["name"] == "away_from_zeros"]
    conds = [parse_cond(c) for c in rule.get("conditions", [])
             if c["applicant"]["name"] not in ("away_from_zeros", "off_cut_real", "off_cut_real_thin",
                                               "off_cut_complex")]
    # branch cuts: the rule claims nothing where one of these is 0 or a negative real number
    cuts = [parse(c["arguments"][0]["object"]) for c in rule.get("conditions", [])
            if c["applicant"]["name"] in (("off_cut_real", "off_cut_real_thin") if real else ("off_cut_complex",))]
    params = sorted((tree_vars(F, set()) | tree_vars(G, set())) - {x})
    good, tried = 0, 0
    for _ in range(150):
        env = sample_params(params, conds, real, rng)
        if env is None:
            return ("undetermined", "no parameter values satisfying the conditions were found")
        for i in range(8):
            if i < 2:
                t = complex(rng.choice((1.0, -1.0, 0.5, 2.0, -0.5, -2.0)))
            elif real:
                t = complex(rng.uniform(-2.5, 2.5))
            else:
                t = complex(rng.uniform(-2, 2), rng.uniform(-2, 2))
            if any(near_zero(e, {**env, x: t}, real) for e in away) or any(
                    on_cut(e, {**env, x: t}, real) for e in cuts):
                continue
            r = check_point(F, G, holes, env, x, t, real)
            if r is None:
                continue
            tried += 1
            if not r[0]:
                w = ", ".join(f"{k} = {fmtz(v)}" for k, v in sorted(env.items()))
                return ("likely false", f"at {w}, {x} = {fmtz(t)}: {r[1]}")
            good += 1
            break
        if good >= points:
            return ("likely true", f"{good} points match")
    return ("undetermined", f"{good} of {tried} usable points match")


def fmtz(z: complex) -> str:
    if abs(z.imag) < 1e-12:
        return f"{z.real:.6g}"
    return f"{z.real:.6g}{z.imag:+.6g}i"


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("export", nargs="?", type=pathlib.Path, default=ROOT / "generated")
    ap.add_argument("--out", type=pathlib.Path)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--all", action="store_true", help="screen every rule record, not only the stated ones")
    ap.add_argument("--limit", type=int, default=0, help="screen at most this many rules")
    a = ap.parse_args(argv)
    out = a.out or a.export / "screen"
    data = json.loads((a.export / "integration.osr.json").read_text(encoding="utf-8"))
    rules = [r for r in data["rules"] if a.all or any(MARKER in f for f in r.get("findings", []))]
    if a.limit:
        rules = rules[:a.limit]
    results = {}
    for r in rules:
        rng = random.Random(f"{a.seed}:{r['id']}")
        res = {}
        for dom, real in (("real", True), ("complex", False)):
            try:
                res[dom] = screen_rule(r, real, rng)
            except (ValueError, KeyError, RecursionError) as e:
                res[dom] = ("undetermined", f"screen error: {e!r}")
        results[r["id"]] = {"legacy_id": r.get("legacy_id"), **{d: {"verdict": v, "detail": w}
                                                                   for d, (v, w) in res.items()}}
    out.mkdir(parents=True, exist_ok=True)
    (out / "screen.json").write_text(json.dumps(results, indent=1, sort_keys=True, ensure_ascii=False) + "\n",
                                     encoding="utf-8")
    for verdict, name in (("likely false", "likely-false.txt"), ("likely true", "likely-true.txt")):
        lines = []
        for rid, v in sorted(results.items()):
            doms = [d for d in ("real", "complex") if v[d]["verdict"] == verdict]
            if doms:
                lines.append(f"{rid}\t{','.join(doms)}\t" + " | ".join(v[d]["detail"] for d in doms))
        (out / name).write_text("\n".join(lines) + ("\n" if lines else ""), encoding="utf-8")
    from collections import Counter
    for d in ("real", "complex"):
        c = Counter(v[d]["verdict"] for v in results.values())
        print(f"{d}: " + ", ".join(f"{k} {n}" for k, n in sorted(c.items())))
    print(f"{len(results)} rules screened -> {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
