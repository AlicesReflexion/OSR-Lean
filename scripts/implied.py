"""Whether a condition of a rule's statement follows from RUBI's tests for the rule.

Read by scripts/state_rubi_rules.py. The conditions are the tuples that it writes as `Cond`s. The
steps are few and each is simple, so that a condition can follow and `follows` does not see it; it
does not call a condition implied that is not. data/condition-ranges.tsv then says why it follows.

Over ℝ, `gt` compares reals. Over ℂ, u > 0 says that u is real and positive; a square root has no
value there on the negative real axis, so in both domains only the root of a u ≥ 0 is known to have one.
"""

from __future__ import annotations

import itertools
from fractions import Fraction

ZERO = ("int", 0)


def add(p: dict, q: dict, k=1) -> dict:
    out = dict(p)
    for m, c in q.items():
        out[m] = out.get(m, 0) + k * c
    return {m: c for m, c in out.items() if c}


def times(p: dict, q: dict) -> dict:
    out: dict = {}
    for (m, c), (n, d) in itertools.product(p.items(), q.items()):
        e = dict(m)
        for a, k in n:
            e[a] = e.get(a, 0) + k
        key = tuple(sorted(((a, k) for a, k in e.items() if k), key=repr))
        out[key] = out.get(key, 0) + c * d
    return {m: c for m, c in out.items() if c}


def constant(p: dict):
    """The number that `p` is, or None."""
    return p.get((), Fraction(0)) if set(p) <= {()} else None


def poly(e) -> dict:
    """`e` as a sum of monomials (sorted (atom, exponent) pairs -> coefficient). A square root, the
    inverse of a sum, and a power with another exponent are atoms."""
    if e[0] == "int":
        return {(): Fraction(e[1])} if e[1] else {}
    if e[0] == "app2" and e[1] == "add":
        return add(poly(e[2]), poly(e[3]))
    if e[0] == "app2" and e[1] == "mul":
        return times(poly(e[2]), poly(e[3]))
    if e[0] == "pow" and e[2][0] == "int":
        p, n = poly(e[1]), e[2][1]
        if n >= 0:
            out = {(): Fraction(1)}
            for _ in range(n):
                out = times(out, p)
            return out
        if len(p) == 1:
            (m, c), = p.items()
            return {tuple((a, k * n) for a, k in m): Fraction(c) ** n}
    return {((repr(e), 1),): Fraction(1)}


def ratio(p: dict, q: dict) -> tuple[tuple, Fraction] | None:
    """The monomial and the number k with p = k m q, or None."""
    if len(p) != len(q) or not p:
        return None
    n, d = next(iter(q.items()))
    for m, c in p.items():
        inverse = {tuple((a, -k) for a, k in n): Fraction(1) / d}
        t = times({m: c}, inverse)
        if times(t, q) == p:
            return next(iter(t.items()))
    return None


class Facts:
    """Literals that hold together, in the domain "R" or "C"."""

    def __init__(self, literals: list, domain: str):
        self.domain = domain
        self.positive: list[tuple[dict, bool]] = []  # u with u > 0 (True) or u ≥ 0
        self.nonzero: list[dict] = []
        self.zero: list[dict] = []
        self.integer: list[dict] = []
        self.not_integer: list[dict] = []
        for c in literals:
            if c[0] in ("gt", "ge"):
                u = add(poly(c[1]), poly(c[2]), -1)
                self.positive.append((u, c[0] == "gt"))
                if c[0] == "gt":
                    self.nonzero.append(u)
            elif c[0] in ("ne", "eq"):
                (self.nonzero if c[0] == "ne" else self.zero).append(add(poly(c[1]), poly(c[2]), -1))
            elif c[0] in ("int", "nint"):
                (self.integer if c[0] == "int" else self.not_integer).append(poly(c[1]))
        for p in [q for q in self.nonzero if len(q) == 1]:
            # A product that is not 0 has no factor 0, and no denominator 0.
            for a, _ in next(iter(p)):
                if a.startswith("('pow'"):
                    e = eval(a, {"__builtins__": {}})  # the repr of a tuple of strings and numbers
                    if e[2][0] == "int" and e[2][1] < 0:
                        self.nonzero.append(poly(e[1]))
        if domain == "R":  # u - v² > 0 gives u > 0
            for q, strict in list(self.positive):
                rest = {m: c for m, c in q.items() if c > 0 or not m or any(k % 2 for _, k in m)}
                if rest and rest != q:
                    self.positive.append((rest, strict))
                    self.nonzero += [rest] if strict else []

    def sum_sign(self, p: dict) -> tuple[int, bool] | None:
        """The sign of a sum of two facts: p = k u + l v + r with k, l, and the number r of one sign."""
        for u, s in self.positive:
            for v, t in self.positive:
                for m in u:
                    if m and m in p and m not in v:
                        k = p[m] / u[m]
                        rest = add(p, u, -k)
                        for n in v:
                            if n and n in rest:
                                j = rest[n] / v[n]
                                r = constant(add(rest, v, -j))
                                if r is not None and j * k > 0 and r * k >= 0:
                                    return (1 if k > 0 else -1, s or t or r != 0)
                                break
        return None

    def is_integer(self, p: dict) -> bool:
        k = constant(p)
        if k is not None:
            return k.denominator == 1
        for q in self.integer:  # p = k q + r with integers k and r
            m = next((m for m in q if m and m in p), None)
            if m:
                k = p[m] / q[m]
                r = constant(add(p, q, -k))
                if r is not None and k.denominator == r.denominator == 1:
                    return True
        return False

    def is_zero(self, p: dict) -> bool:
        return not p or any(ratio(p, q) for q in self.zero)

    def sign(self, p: dict) -> tuple[int, bool] | None:
        """(1, strict) if p > 0 or p ≥ 0, (-1, strict) if p < 0 or p ≤ 0, else None."""
        k = constant(p)
        if k is not None:
            return (1 if k > 0 else -1, True) if k else (1, False)
        best = None
        for q, strict in self.positive:
            m = next(iter(q))
            for m in q:  # p = k q + r with a number r
                if m and m in p:
                    k = p[m] / q[m]
                    r = constant(add(p, q, -k))
                    if r is not None and (r == 0 or (r > 0) == (k > 0)):
                        found = (1 if k > 0 else -1, strict or r != 0)
                        best = found if best is None or found[1] else best
                    break
            if self.domain == "R" and (t := ratio(p, q)) and all(e % 2 == 0 for _, e in t[0]):
                if strict and self.monomial_nonzero(t[0]):
                    return (1 if t[1] > 0 else -1, True)
        if best:
            return best
        if self.domain == "R" and len(p) == 1:
            # The sign of a product depends only on which exponents are odd.
            (m, c), = p.items()
            odd = {a for a, e in m if e % 2}
            if not odd and self.monomial_nonzero(m):
                return (1 if c > 0 else -1, True)
            for q, strict in self.positive:
                if len(q) == 1 and strict:
                    (n, d), = q.items()
                    if {a for a, e in n if e % 2} == odd and self.monomial_nonzero(m):
                        return (1 if c * d > 0 else -1, True)
        if s := self.sum_sign(p):
            return s
        root = self.root_part(p)
        if root and self.domain == "R":  # A + b √R > 0 if b > 0 and b² R > A²
            a, b, r = root
            s = self.sign(add(times(times(b, b), r), times(a, a), -1))
            t = self.sign(b)
            if s == (1, True) and t and t[1]:
                return (t[0], True)
        return None

    def monomial_nonzero(self, m: tuple) -> bool:
        return all(self.is_nonzero({((a, 1),): Fraction(1)}, False) for a, _ in m)

    def root_part(self, p: dict):
        """(A, B, R) with p = A + B √R, for one square root in p."""
        atoms = {a for m in p for a, _ in m if a.startswith("('app2', 'root'")}
        if len(atoms) != 1:
            return None
        (a,) = atoms
        e = eval(a, {"__builtins__": {}})  # an atom is the repr of a tuple of strings and numbers
        if e[3] != ("int", 2) or any(dict(m).get(a, 0) not in (0, 1) for m in p):
            return None
        rest = {m: c for m, c in p.items() if a not in dict(m)}
        by = {tuple(x for x in m if x[0] != a): c for m, c in p.items() if a in dict(m)}
        return rest, by, poly(e[2])

    def is_nonzero(self, p: dict, deep: bool = True) -> bool:
        k = constant(p)
        if k is not None:
            return k != 0
        if any((t := ratio(p, q)) and (not t[0] or deep and self.monomial_nonzero(t[0])) for q in self.nonzero):
            return True
        if len(p) == 2:  # a - b divides a² - b²
            (m, u), (n, v) = p.items()
            square = times(p, {m: u, n: -v})
            if any((t := ratio(square, q)) and not t[0] for q in self.nonzero):
                return True
        if len(p) == 1 and not deep:
            # A factor of a product that is not 0.
            ((m, _),) = p.items()
            if len(m) == 1 and any(len(q) == 1 and m[0][0] in dict(next(iter(q))) for q in self.nonzero):
                return True
        if len(p) == 1 and deep:
            ((m, _),) = p.items()
            if len(m) > 1 or m[0][1] != 1:
                return self.monomial_nonzero(m)
        if self.domain == "R" or not deep:
            s = self.sign(p) if deep else None
        else:
            s = self.sign(p)
        if s and s[1]:
            return True
        for q, whole in [(q, False) for q in self.not_integer] + [(q, True) for q in self.integer]:
            for m in q:  # p = k q + r is 0 only for q = -r/k
                if m and m in p:
                    k = p[m] / q[m]
                    r = constant(add(p, q, -k))
                    if r is not None and ((r / k).denominator == 1) != whole:
                        return True
                    break
        if deep and (root := self.root_part(p)):
            a, b, r = root
            if not a and self.is_nonzero(b):
                return self.has_root(r) and self.is_nonzero(r)
            # (A + B √R) (A - B √R) = A² - B² R
            if self.has_root(r):
                return self.is_nonzero(add(times(a, a), times(times(b, b), r), -1))
        return False

    def has_root(self, r: dict) -> bool:
        s = self.sign(r)
        return bool(s and s[0] == 1)

    def contradictory(self) -> bool:
        return any(self.is_nonzero(z) for z in self.zero if z) or any(
            (s := self.sign(u)) and s[0] == -1 and (s[1] or strict)
            for u, strict in self.positive) or any(not q for q in self.nonzero)


def nonzero_term(f: Facts, e) -> bool:
    """e ≠ 0, with a value."""
    if e[0] == "app2" and e[1] == "mul":
        return nonzero_term(f, e[2]) and nonzero_term(f, e[3])
    if e[0] == "app2" and e[1] == "root" and e[3] == ("int", 2):
        return f.sign(poly(e[2])) == (1, True)
    return f.is_nonzero(poly(e))


def holds(f: Facts, c: tuple) -> bool:
    kind = c[0]
    if kind == "or":
        return holds(f, c[1]) or holds(f, c[2])
    if kind == "defined":
        e = c[1]
        if e[0] == "pow":  # u^p with u > 0, or with u ≠ 0 and an integer p
            u = poly(e[1])
            return defined_term(f, e[1]) and (f.sign(u) == (1, True) or
                                              nonzero_term(f, e[1]) and f.is_integer(poly(e[2])))
        return e[0] == "app2" and e[1] == "root" and e[3] == ("int", 2) and defined_term(f, e[2]) and \
            f.has_root(poly(e[2]))
    if kind == "int":
        return f.is_integer(poly(c[1]))
    if kind == "nint":  # u ± q is an integer and q is none, or the other way round
        return any((r := constant(add(poly(c[1]), q, k))) is not None and (r.denominator == 1) != whole
                   for qs, whole in ((f.not_integer, False), (f.integer, True)) for q in qs for k in (1, -1))
    if kind == "eq":
        factors, e = [], c[1]
        while c[2] == ZERO and e[0] == "app2" and e[1] == "mul":
            factors.append(e[3])
            e = e[2]
        return any(f.is_zero(poly(x)) for x in [*factors, e]) or f.is_zero(add(poly(c[1]), poly(c[2]), -1))
    p = add(poly(c[1]), poly(c[2]), -1)
    if kind == "ne":
        return c[2] == ZERO and nonzero_term(f, c[1]) or f.is_nonzero(p)
    if kind in ("gt", "ge"):
        s = f.sign(p)
        return bool(s and s[0] == 1 and (s[1] or kind == "ge" or f.is_nonzero(p))) or kind == "ge" and not p
    return False


def defined_term(f: Facts, e) -> bool:
    """Whether every denominator in e is known to be nonzero."""
    if e[0] == "pow" and e[2][0] == "int" and e[2][1] < 0:
        return f.is_nonzero(poly(e[1])) and defined_term(f, e[1])
    return all(defined_term(f, x) for x in e if isinstance(x, tuple))


def literals(c: tuple) -> list:
    """The conditions of an `or`."""
    return literals(c[1]) + literals(c[2]) if c[0] == "or" else [c]


def follows(c: tuple, known: list, domain: str) -> bool:
    """Whether `c` follows from the `known` conditions in the domain "R" or "C".

    One condition of each `or` holds.  They are tried one `or` after the other, and only as far as
    `c` is still open: all combinations at once are too many for a rule with several long tests."""
    if c in known:
        return True
    ors = sorted((ls for ls in map(literals, known) if len(ls) > 1), key=len)

    def go(case: list, ors: list) -> bool:
        f = Facts(case, domain)
        if holds(f, c) or f.contradictory():
            return True
        ors = [ls for ls in ors if not any(x in case for x in ls)]
        return bool(ors) and all(go(case + [x], ors[1:]) for x in ors[0])
    return go([ls[0] for ls in map(literals, known) if len(ls) == 1], ors)
