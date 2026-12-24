#!/usr/bin/env python3
"""Compare the definitions of the symbols with independent implementations at random points.

    uv run --with mpmath python scripts/check_definitions.py [--wolfram] [--points 300] [--only NAME]

Each entry of CHECKS writes the definition of OSR/Interp.lean or OSR/Heads/*.lean again as a formula
(an integral, a series, a combination of logarithms) and compares it with mpmath's own function and,
with --wolfram, with Wolfram Engine's (wolframscript).  A third of the points are ordinary, a third are
close to the branch cuts (at a distance of 1e-3 to 1e-6, on both sides), and a third have large
arguments.  Points where the definition has no value are not drawn.

This is a test with samples, not a proof.  It needs mpmath.  A definition that uses the same formula as
the reference would prove nothing, so the formulas here are those of the Lean definitions, and none of
them calls the function that it is compared with.
"""
from __future__ import annotations

import argparse
import random
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

import mpmath as mp
from mpmath import mpc, mpf, pi, exp, log, sqrt, sin, cos, j

mp.mp.dps = 20
R = random.Random(20261223)
TOL = mpf(10) ** -9


# ---------------------------------------------------------------- integrals

def segment(f, z, poles=(), start=0):
    """The integral of f along the segment from `start` to z.  `poles` are the singular points of f; the
    path is divided at the points closest to them."""
    d = mpc(z) - start
    if d == 0:
        return mpc(0)
    cuts = {mpf(0), mpf(1)} | {t for p in poles if 0 < (t := mp.re((mpc(p) - start) / d)) < 1}
    n = max(1, min(40, int(abs(d) / 3)))
    cuts |= {mpf(k) / n for k in range(n + 1)}
    return d * mp.quad(lambda t: f(start + d * t), sorted(cuts))


def slope(f, z):
    return segment(lambda t: (f(t) - f(mpf(0))) / t if t else mpc(0), z)


def off_cut(z):
    """Complex.slitPlane."""
    return mp.im(z) != 0 or mp.re(z) > 0


def csqrt(z):
    return exp(log(z) / 2) if z else mpc(0)


def off_one(z):
    return off_cut(1 - z)


def nonpos_int(a):
    return mp.im(a) == 0 and mp.isint(mp.re(a)) and mp.re(a) <= 0


def ray(B, fs, z, poles):
    """rayIntegral: B int_0^1 t^(B-1) f(t z) dt, with integrations by parts for Re B <= 0.  fs(k) is the
    k-th derivative of f."""
    N = max(0, int(mp.ceil(1 - mp.re(B))))

    def go(k, B):
        f = fs(k)
        if k == N:
            cuts = {mpf(0), mpf(1)} | {t for p in poles if z and 0 < (t := mp.re(mpc(p) / z)) < 1}
            return B * mp.quad(lambda t: mpc(t) ** (B - 1) * f(t * z), sorted(cuts))
        return f(z) - z / (B + 1) * go(k + 1, B + 1)
    return go(0, B)


# ---------------------------------------------------------------- the definitions

def arcsin(z):
    return -j * log(j * z + csqrt(1 - z * z))


def f21(a, b, z):
    return ray(b, lambda k: lambda w: mp.rf(a, k) * mpc(1 - w) ** (-a - k), z, [1])


def appell(a, b1, b2, x, y):
    def fs(k):
        return lambda w: mp.fsum(mp.binomial(k, i) * mp.rf(b1, i) * x ** i * mpc(1 - x * w) ** (-b1 - i)
                                 * mp.rf(b2, k - i) * y ** (k - i) * mpc(1 - y * w) ** (-b2 - k + i)
                                 for i in range(k + 1))
    return ray(a, fs, mpf(1), [1 / x, 1 / y])


def f32(s, z):
    """hypergeometric3F2 for Re s > 1/2, where no integration by parts is needed.  The inner function is
    mpmath's 2F1, which is compared with its own definition above."""
    near = [t for t in (mp.re(1 / mpc(z)),) if 0 < t < 1]
    return s * mp.quad(lambda t: t ** (s - 1) * mpc(1 - t * z) ** mpf(-0.5)
                       * mp.hyp2f1(mpf(1) / 2, s - mpf(1) / 2, s + mpf(1) / 2, t * z), [0, *(near or [mpf(1) / 2]), 1])


def polylog(s, z):
    """z / Gamma(s) int_0^oo x^(s-1) e^-x / (1 - z e^-x) dx for Re s > 0 (DLMF 25.12.11), the analytic
    continuation of the series; the series itself for |z| < 1."""
    if abs(z) < mpf(1) / 2 or mp.re(s) <= 0:
        return mp.nsum(lambda n: mpc(z) ** n / mpc(n) ** s, [1, mp.inf], method="d") if z else mpc(0)
    at = mp.re(log(z))
    # x = u^k, because x^(s-1) is steep at 0 for small Re s
    k = max(1, int(mp.ceil(2 / mp.re(s))))
    cuts = sorted({mpf(0), mpf(1), mpf(8) ** (mpf(1) / k), mpf(100) ** (mpf(1) / k)}
                  | ({at ** (mpf(1) / k)} if 0 < at < 60 else set()))
    f = lambda x: exp(-x) / (1 - z * exp(-x))
    return z * mp.rgamma(s) * mp.quad(lambda u: k * mpc(u) ** (k * s - 1) * f(u ** k), cuts)


def pfq(upper, lower, z):
    """The series of the generalized hypergeometric function, for at most as many upper as lower parameters."""
    with mp.workdps(40):
        term = total = mpc(1)
        n = 0
        while n < 20 or abs(term) > mpf(10) ** -35:
            term *= z * mp.fprod(a + n for a in upper) / mp.fprod(b + n for b in lower) / (n + 1)
            total += term
            n += 1
        return total


def amp(h, phi, m, extra=(), complete=None):
    """ampIntegral: along the real axis to the nearest multiple of pi, and from there with
    sin(theta) = t sin(phi).  h is the kernel, a function of sin(theta)^2."""
    k = int(mp.nint(mp.re(phi) / pi))
    s = sin(phi - k * pi)
    roots = [1] + [1 / csqrt(c) for c in (m, *extra) if c]
    out = segment(lambda w: h(w * w) / csqrt(1 - w * w), s, roots + [-r for r in roots])
    if k:
        if complete is None:
            on = sorted({mpf(0), pi / 2} | {mp.re(mp.asin(r)) for r in roots
                                            if 0 < mp.re(mp.asin(r)) < pi / 2})
            complete = mp.quad(lambda t: h(mpc(sin(t)) ** 2), on)
        out += 2 * k * complete
    return out


def ell_f(phi, m):
    return amp(lambda s: 1 / csqrt(1 - m * s), phi, m)


def ell_e(phi, m):
    return amp(lambda s: csqrt(1 - m * s), phi, m)


def ell_pi(n, phi, m):
    complete = None
    if mp.im(n) == 0 and mp.re(n) > 1:  # the principal value, by the change of characteristic n -> m/n
        complete = ell_f(pi - mpf(10) ** -30, m) / 2 - amp(
            lambda s: 1 / ((1 - m / n * s) * csqrt(1 - m * s)), pi, m, (m / n,)) / 2
    return amp(lambda s: 1 / ((1 - n * s) * csqrt(1 - m * s)), phi, m, (n,), complete)


def real_ell_pi(n, phi, m):
    q = lambda c: mp.quad(lambda t: 1 / ((1 - c * sin(t) ** 2) * sqrt(1 - m * sin(t) ** 2)), mp.linspace(0, phi, 6))
    if not (n > 1 and m < n):
        return q(n)
    p, d = sqrt((n - 1) * (1 - m / n)), sqrt(1 - m * sin(phi) ** 2)
    return q(0) - q(m / n) + log(abs((d * cos(phi) + p * sin(phi)) / (d * cos(phi) - p * sin(phi)))) / (2 * p)


def hurwitz(s, a):
    """The series for Re s > 1; else hurwitzStep: k integrations from 1, written as Taylor's formula with
    the remainder as one integral (Cauchy's formula for repeated integration)."""
    if mp.re(s) > 1:
        # the series, summed with Euler and Maclaurin's formula from the 30th term
        N, z = 30, a + 30
        out = mp.fsum((n + a) ** -s for n in range(N)) + z ** (1 - s) / (s - 1) + z ** -s / 2
        return out + mp.fsum(mp.bernoulli(2 * k) / mp.factorial(2 * k) * mp.rf(s, 2 * k - 1) * z ** (-s - 2 * k + 1)
                             for k in range(1, 12))
    if s == 0:
        return mpf(1) / 2 - a
    k = int(mp.floor(2 - mp.re(s)))
    if mp.im(s) == 0 and mp.isint(s):  # the pole of zeta(s + j) at s + j = 1, met by hurwitzStep 0
        return None
    head = mp.fsum((-1) ** i * mp.rf(s, i) * mp.zeta(s + i) * (a - 1) ** i / mp.factorial(i) for i in range(k))
    return head + (-1) ** k * mp.rf(s, k) / mp.factorial(k - 1) * segment(
        lambda t: (a - t) ** (k - 1) * hurwitz(s + k, t), a, start=1)


def euler_gamma(z):
    """Euler's integral for Re z > 1, and gamma(z) = gamma(z + 1) / z."""
    if mp.re(z) <= 1:
        return euler_gamma(z + 1) / z
    return mp.quad(lambda t: mpc(t) ** (z - 1) * exp(-t), [0, 1, *range(4, 80, 4), mp.inf])


def inc_gamma(a, z):
    tail = mp.quad(lambda t: t ** (a - 1) * exp(-t), [1, 4, 20, mp.inf])
    return tail - segment(lambda w: mpc(w) ** (a - 1) * exp(-w), z, [0], start=1)


def bessel(n, z):
    n = mpc(n)
    if mp.im(n) == 0 and mp.isint(n.real) and n.real < 0:
        return (-1) ** int(n.real) * bessel(-n, z)
    with mp.workdps(20 + int(abs(z))):
        w, term, out, k = -(mpc(z) / 2) ** 2, mpc(mp.rgamma(n + 1)), mpc(0), 0
        while abs(term) > mpf(10) ** (-mp.mp.dps) * (abs(out) + mpf(10) ** -30) or k < abs(z):
            out += term
            k += 1
            term *= w / (k * (n + k))
        return out * (mpc(z) / 2) ** n


def re_polylog(n, x):
    li = lambda y: mp.nsum(lambda k: y ** k / k ** n, [1, mp.inf]) if abs(y) < mpf("0.9") else mp.re(polylog(n, y))
    if x < 1:
        return mp.re(polylog(mpf(n), x))
    L, li = log(x), li(1 / x)
    return {2: pi ** 2 / 3 - L ** 2 / 2 - li, 3: li + pi ** 2 / 3 * L - L ** 3 / 6,
            4: -li + pi ** 4 / 45 + pi ** 2 / 6 * L ** 2 - L ** 4 / 24}[n]


def omega_ok(z, w):
    """w is the principal product logarithm: w e^w = z and |Im(w + log w)| < pi, or w is real and >= -1."""
    if abs(w * exp(w) - z) > TOL * (1 + abs(z)):
        return False
    return abs(mp.im(w)) < mpf(10) ** -15 and mp.re(w) >= -1 or abs(mp.im(w + log(w))) < pi


# ---------------------------------------------------------------- points

def q(lo, hi, digits=2):
    return mpf(R.randint(int(lo * 10 ** digits), int(hi * 10 ** digits))) / 10 ** digits


def small():
    return mpf(10) ** -R.randint(3, 6) * R.choice([-1, 1])


def box(r=4):
    return mpc(q(-r, r), q(-r, r))


def param(r=2):
    return q(-r, r) if R.random() < .5 else mpc(q(-r, r), q(-r, r))


def near(cut):
    """A point beside the cut; cut() is a random point on it, the offset is across it."""
    def draw():
        z = mpc(cut())
        return z + (small() if mp.re(z) == 0 and mp.im(z) != 0 else j * small())
    return draw


def mix(cut=None, big=50, r=4):
    a = near(cut) if cut else (lambda: box(r))
    return lambda: R.choice([lambda: box(r), a, lambda: box(big)])()


neg = lambda: -q(0.01, 6)
two = lambda: R.choice([-1, 1]) * q(1.01, 6)
imag = lambda: j * two()
over = lambda: q(1.01, 6)
lin = lambda big=30: R.choice([lambda: q(-4, 4), lambda: q(-big, big)])()


def ell_point(third):
    def draw():
        phi = mpc(q(-7, 7), q(-1.6, 1.6)) if R.random() < .5 else mpc(q(-1.5, 1.5), q(-1.6, 1.6))
        m = param(3)
        ok = lambda c: off_cut(1 - c * sin(phi) ** 2) and abs(1 - c * sin(phi) ** 2) > .01
        if not ok(m) or abs(cos(mp.re(phi))) < .01 or m == 1:
            return None
        if not third:
            return phi, m
        n = param(3)
        if not ok(n) or n == 1 or n == 0 or mp.im(n) == 0 and mp.im(m) == 0 and 1 < mp.re(n) <= mp.re(m):
            return None
        return n, phi, m
    return draw


def real_pi_point():
    n, phi, m = q(-3, 5), q(-7, 7), q(-3, 2.5)
    if min(1 - m * sin(t) ** 2 for t in mp.linspace(0, phi, 60)) < .02 or abs(1 - n * sin(phi) ** 2) < .02 or n in (0, 1):
        return None
    return n, phi, m


def f21_point():
    a, b = param(), param()
    z = mix(over, 12)()
    return None if nonpos_int(b) or not off_one(z) or abs(mp.re(b) - mp.nint(mp.re(b))) < .02 else (a, b, z)


def pfq_point():
    c, d = param(3), param(3)
    return None if nonpos_int(c) or nonpos_int(d) else (param(3), param(3), c, d, box(6), mpf(R.randint(0, 2)))


def split_pfq(p):
    a, b, c, d, z, kind = p
    return [a, b][:2 if kind == 2 else 1], [c, d][:1 if kind == 0 else 2], z


def appell_point():
    a, b, c = q(-0.9, 3), param(1.5), param(1.5)
    x, y = (R.choice([lambda: mpc(q(-.6, .6), q(-.6, .6)), lambda: mpc(q(-.8, .8))])() for _ in "xy")
    return None if abs(a) < .05 or x == 0 or y == 0 else (a, b, c, x, y)


one = lambda draw, ok=lambda z: True: lambda: (z,) if ok(z := draw()) else None

# name: (points, definition, mpmath, Wolfram Language)
CHECKS = {
    "root": (one(mix(neg), off_cut), csqrt, mp.sqrt, "Sqrt[#1]"),
    "arcsin": (one(mix(two), lambda z: off_cut(1 - z * z)), arcsin, mp.asin, "ArcSin[#1]"),
    "arccos": (one(mix(two), lambda z: off_cut(1 - z * z)), lambda z: pi / 2 - arcsin(z), mp.acos, "ArcCos[#1]"),
    "arcsinh": (one(mix(imag), lambda z: off_cut(z * z + 1)), lambda z: log(z + csqrt(z * z + 1)), mp.asinh, "ArcSinh[#1]"),
    "arccosh": (one(mix(lambda: 1 - q(0.01, 6)), lambda z: off_cut(z - 1)),
                lambda z: log(z + csqrt(z - 1) * csqrt(z + 1)), mp.acosh, "ArcCosh[#1]"),
    "arctanh": (one(mix(two), lambda z: off_cut(1 + z) and off_cut(1 - z)),
                lambda z: (log(1 + z) - log(1 - z)) / 2, mp.atanh, "ArcTanh[#1]"),
    "arctan (off its cuts)": (one(mix(imag), lambda z: off_cut(1 + z * z)),
                              lambda z: -j / 2 * log((1 + z * j) / (1 - z * j)), mp.atan, "ArcTan[#1]"),
    "Erf": (one(mix(None, 7)), lambda z: 2 / sqrt(pi) * segment(lambda t: exp(-t * t), z), mp.erf, "Erf[#1]"),
    "Erfc": (one(mix(None, 7)), lambda z: 1 - 2 / sqrt(pi) * segment(lambda t: exp(-t * t), z), mp.erfc, "Erfc[#1]"),
    "Erfi": (one(mix(None, 7)), lambda z: 2 / sqrt(pi) * segment(lambda t: exp(t * t), z), mp.erfi, "Erfi[#1]"),
    "FresnelS": (one(mix(None, 6)), lambda z: segment(lambda t: sin(pi * t * t / 2), z), mp.fresnels, "FresnelS[#1]"),
    "FresnelC": (one(mix(None, 6)), lambda z: segment(lambda t: cos(pi * t * t / 2), z), mp.fresnelc, "FresnelC[#1]"),
    "SinIntegral": (one(mix(None, 30)), lambda z: slope(sin, z), mp.si, "SinIntegral[#1]"),
    "SinhIntegral": (one(mix(None, 30)), lambda z: slope(mp.sinh, z), mp.shi, "SinhIntegral[#1]"),
    "CosIntegral": (one(mix(neg, 30), off_cut), lambda z: mp.euler + log(z) + slope(cos, z), mp.ci, "CosIntegral[#1]"),
    "CoshIntegral": (one(mix(neg, 30), off_cut), lambda z: mp.euler + log(z) + slope(mp.cosh, z), mp.chi, "CoshIntegral[#1]"),
    "ExpIntegralEi": (one(mix(neg, 30), off_cut), lambda z: mp.euler + log(z) + slope(exp, z), mp.ei, "ExpIntegralEi[#1]"),
    "ExpIntegralEi over R": (one(lin, lambda x: x != 0), lambda x: mp.euler + log(abs(x)) + slope(exp, x), mp.ei, "ExpIntegralEi[#1]"),
    "LogIntegral": (one(mix(lambda: 1 - q(.01, 5)), lambda z: off_cut(z - 1)),
                    lambda z: mp.euler + log(log(z)) + slope(exp, log(z)), mp.li, "LogIntegral[#1]"),
    "LogIntegral over R": (one(lambda: q(.01, 40), lambda x: x != 1),
                           lambda x: mp.euler + log(abs(log(x))) + slope(exp, log(x)), mp.li, "LogIntegral[#1]"),
    "Gamma": (one(mix(neg, 20), lambda z: not nonpos_int(z)), euler_gamma, mp.gamma, "Gamma[#1]"),
    "Gamma[a, z]": (lambda: (a, z) if off_cut(z := mix(neg, 25)()) and not nonpos_int(a := param(3)) else None,
                    inc_gamma, lambda a, z: mp.gammainc(a, z), "Gamma[#1,#2]"),
    "Gamma[n, z], n = 1, 2, ...": (lambda: (mpf(R.randint(1, 6)), box(8)), inc_gamma, lambda a, z: mp.gammainc(a, z), "Gamma[#1,#2]"),
    "ExpIntegralE": (lambda: (n, z) if off_cut(z := mix(neg, 25)()) else None if (n := param(3)) is None else None, None, None, None),
    "LogGamma": (one(mix(neg, 30), off_cut), lambda z: segment(mp.digamma, z, start=1, poles=range(0, -31, -1)), mp.loggamma, "LogGamma[#1]"),
    "PolyGamma[n, z], n = 0 to 4": (lambda: (mpf(R.randint(0, 4)), mix(neg, 30)()), lambda n, z: mp.diff(
        lambda w: mp.diff(mp.gamma, w) / mp.gamma(w), z, int(n), h=mpf(10) ** -9) if n < 2 else None,
        lambda n, z: mp.psi(int(n), z), "PolyGamma[#1,#2]"),
    "Zeta[s, a]": (lambda: (s, a) if abs((s := param(2.9)) - 1) > .05 and mp.re(a := mpc(q(.05, 8), q(-8, 8))) > 0 else None,
                   hurwitz, mp.zeta, "Zeta[#1,#2]"),
    "BesselJ": (lambda: (n, z) if off_cut(z := mix(neg, 30)()) and (n := param(4)) is not None else None, bessel, mp.besselj, "BesselJ[#1,#2]"),
    "BesselJ, integer order": (lambda: (mpf(R.randint(-5, 5)), box(20)), bessel, mp.besselj, "BesselJ[#1,#2]"),
    "Hypergeometric2F1[a, b, b + 1, z]": (f21_point, f21, lambda a, b, z: mp.hyp2f1(a, b, b + 1, z), "Hypergeometric2F1[#1,#2,#2+1,#3]"),
    "HypergeometricPFQ, 3F2": (lambda: (s, z) if off_one(z := mix(over, 6)()) and (s := q(.6, 3)) else None, f32,
                               lambda s, z: mp.hyp3f2(1, s, s, s + mpf(1) / 2, s + 1, z), "HypergeometricPFQ[{1,#1,#1},{#1+1/2,#1+1},#2]"),
    "HypergeometricPFQ, 1F1, 1F2, and 2F2": (pfq_point, lambda *a: pfq(*split_pfq(a)), lambda *a: mp.hyper(*split_pfq(a)),
                                             "HypergeometricPFQ @@ If[#6==0,{{#1},{#3},#5},If[#6==1,{{#1},{#3,#4},#5},{{#1,#2},{#3,#4},#5}]]"),
    "AppellF1[a, b, c, a + 1, x, y]": (appell_point, appell, lambda a, b, c, x, y: mp.appellf1(a, b, c, a + 1, x, y), "AppellF1[#1,#2,#3,#1+1,#4,#5]"),
    "PolyLog": (lambda: (s, z) if off_one(z := mix(over, 30)()) and mp.re(s := R.choice([mpf(R.randint(1, 5)), mpc(q(.1, 4), q(-2, 2))])) > 0 else None,
                polylog, mp.polylog, "PolyLog[#1,#2]"),
    "PolyLog, Re s <= 0, |z| < 1": (lambda: (-q(0, 3), mpc(q(-.6, .6), q(-.6, .6))), polylog, mp.polylog, "PolyLog[#1,#2]"),
    "re_polylog": (lambda: (R.randint(2, 4), x) if (x := R.choice([lambda: 1 + small(), lin, lambda: q(.5, 3)])()) not in (0, 1) else None,
                   re_polylog, lambda n, x: mp.re(mp.polylog(n, x)), "Re[PolyLog[#1,#2]]"),
    "ProductLog": (one(mix(lambda: -exp(-1) - q(.001, 6, 3)), lambda z: z != 0 and (mp.im(z) != 0 or mp.re(z) > -exp(-1))),
                   lambda z: w if omega_ok(z, w := mp.lambertw(z)) else mp.nan, mp.lambertw, "ProductLog[#1]"),
    "EllipticF": (ell_point(False), ell_f, mp.ellipf, "EllipticF[#1,#2]"),
    "EllipticE": (ell_point(False), ell_e, mp.ellipe, "EllipticE[#1,#2]"),
    "EllipticPi": (ell_point(True), ell_pi, mp.ellippi, "EllipticPi[#1,#2,#3]"),
    "EllipticPi over R": (real_pi_point, real_ell_pi, lambda n, p, m: mp.re(mp.ellippi(n, p, m)), "Re[EllipticPi[#1,#2,#3]]"),
}


def e_point():
    n, z = param(3), mix(neg, 25)()
    return (n, z) if off_cut(z) and not (mp.im(n) == 0 and mp.isint(n) and n > 0) else None


CHECKS["ExpIntegralE"] = (e_point, lambda n, z: mpc(z) ** (n - 1) * inc_gamma(1 - n, z), mp.expint, "ExpIntegralE[#1,#2]")


def digamma_derivative(n, z):
    """The n-th derivative of Gamma'/Gamma by Cauchy's formula on a small circle; Gamma' the same way."""
    r = min(mpf(1) / 4, min(abs(z + k) for k in range(0, 60)) / 2)
    if r < mpf(10) ** -7:
        return None
    N = 48
    psi = lambda w: mp.fsum(mp.gamma(w + r / 2 * mp.expjpi(mpf(2) * k / N)) * mp.expjpi(-mpf(2) * k / N)
                            for k in range(N)) / (N * r / 2) / mp.gamma(w)
    return mp.factorial(n) * mp.fsum(psi(z + r / 2 * mp.expjpi(mpf(2) * k / N)) * mp.expjpi(-mpf(2) * k * int(n) / N)
                                     for k in range(N)) / (N * (r / 2) ** int(n))


CHECKS["PolyGamma[n, z], n = 0 to 4"] = (
    CHECKS["PolyGamma[n, z], n = 0 to 4"][0], digamma_derivative, lambda n, z: mp.psi(int(n), z), "PolyGamma[#1,#2]")
# mpmath has no function for the orders below -1: the reference is the repeated integral from 0 of log Gamma.
CHECKS["PolyGamma[-2, z]"] = (
    one(mix(neg, 8), off_cut), lambda z: mp.quad(mp.loggamma, [0, 1]) + segment(mp.loggamma, z, start=1, poles=range(0, -9, -1)),
    lambda z: segment(lambda t: mp.loggamma(t), z, poles=range(0, -9, -1)), "PolyGamma[-2,#1]")


# ---------------------------------------------------------------- the comparison

def value(f, p):
    try:
        return f(*p)
    except (ValueError, ZeroDivisionError, mp.libmp.NoConvergence, NotImplementedError):
        return None


def careful(f, p):
    """The value with twice the digits and a finer quadrature: near a cut the path of an integral can pass
    very close to a singular point."""
    old = mp.quad
    mp.quad = lambda g, pts: old(g, pts, maxdegree=12)
    try:
        with mp.workdps(45):
            return value(f, p)
    finally:
        mp.quad = old


def close(a, b):
    return mp.isfinite(a) and mp.isfinite(b) and abs(a - b) <= TOL * (1 + abs(b))


def exact(x):
    """The point as an exact rational for Wolfram, so that a real argument stays real."""
    x = mpc(x)
    r = lambda t: f"Rationalize[SetPrecision[{mp.nstr(t, 18, min_fixed=-30, max_fixed=30)}``25,25],10^-20]"
    return f"({r(x.real)}+I*{r(x.imag)})" if x.imag else r(x.real)


def wolfram(jobs):
    """The values for jobs [(function, points)], as lists of mpc or None."""
    lines = ['p[z_]:=Print[If[NumericQ[z]&&Precision[z]>5,StringRiffle[ToString[CForm[SetPrecision[#,17]]]&/@{Re[z],Im[z]}," "],"none"]]']
    for f, pts in jobs:
        for a in pts:
            lines.append(f"p[Quiet[TimeConstrained[N[({f})&[{','.join(exact(x) for x in a)}],18],20,None]]]")
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "q.wls"
        path.write_text("\n".join(lines))
        out = subprocess.run(["wolframscript", "-file", str(path)], capture_output=True, text=True).stdout.splitlines()
    vals = []
    for line in out:
        try:
            a, b = line.split()
            vals.append(mpc(a, b))
        except ValueError:
            vals.append(None)
    if len(vals) != sum(len(p) for _, p in jobs):
        sys.exit(f"wolframscript returned {len(vals)} values")
    it = iter(vals)
    return [[next(it) for _ in pts] for _, pts in jobs]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--points", type=int, default=300)
    ap.add_argument("--wolfram", action="store_true", help="compare with Wolfram Engine too")
    ap.add_argument("--out", type=Path, help="write the counts to this file (data/definition-checks.tsv)")
    ap.add_argument("--only", help="only the entries whose name contains this")
    ap.add_argument("--show", type=int, default=3, help="how many points that differ to print")
    a = ap.parse_args()
    names = [n for n in CHECKS if not a.only or a.only.lower() in n.lower()]
    bad, table = 0, []
    print(f"{'symbol':36} {'points':>6} {'mpmath: agree':>14} {'differ':>7} {'none':>5}"
          + (f" {'Wolfram: agree':>15} {'differ':>7} {'none':>5}" if a.wolfram else ""))
    for name in names:
        draw, ours, ref, code = CHECKS[name]
        R.seed(name)
        pts, vals = [], []
        while len(pts) < a.points:
            if (p := draw()) is None:
                continue
            pts.append(p)
            vals.append(value(ours, p))
        c, off = Counter(), []
        for i, (p, v) in enumerate(zip(pts, vals)):
            u = value(ref, p)
            if v is None or u is None or not close(v, u):
                vals[i] = v = careful(ours, p)
                u = careful(ref, p)
            k = "none" if v is None or u is None else "agree" if close(v, u) else "differ"
            c[k] += 1
            if k == "differ":
                off.append(("mpmath", p, v, u))
        line = f"{name:36} {len(pts):6} {c['agree']:14} {c['differ']:7} {c['none']:5}"
        if a.wolfram:
            w = Counter()
            for p, v, u in zip(pts, vals, wolfram([(code, pts)])[0]):
                k = "none" if v is None or u is None else "agree" if close(v, u) else "differ"
                w[k] += 1
                if k == "differ":
                    off.append(("Wolfram", p, v, u))
            line += f" {w['agree']:15} {w['differ']:7} {w['none']:5}"
        print(line, flush=True)
        table.append([name, len(pts)] + [c[k] for k in ("agree", "differ", "none")]
                     + ([w[k] for k in ("agree", "differ", "none")] if a.wolfram else [""] * 3))
        for who, p, v, u in off[:a.show]:
            print("    ", who, [mp.nstr(x, 8) for x in p], "ours", mp.nstr(v, 10), "theirs", mp.nstr(u, 10))
        bad += bool(off)
    if a.out:
        head = ["definition", "points"] + [f"{s} {k}" for s in ("mpmath", "wolfram") for k in ("agree", "differ", "no value")]
        old = [l.split("\t") for l in a.out.read_text().splitlines()[1:]] if a.only and a.out.exists() else []
        new = {r[0]: r for r in table}
        table = [new.pop(r[0], r) for r in old] + list(new.values())
        a.out.write_text("".join("\t".join(map(str, r)) + "\n" for r in [head] + table))
    return 1 if bad else 0


if __name__ == "__main__":
    raise SystemExit(main())
