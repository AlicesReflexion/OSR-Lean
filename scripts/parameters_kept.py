#!/usr/bin/env python3
"""Does a changed condition exclude parameters that the old one allowed?

    python3 scripts/parameters_kept.py [BASE] [--samples N]

For every rule whose conditions differ from those of BASE this takes parameters that satisfy the old
conditions, and looks whether the new ones allow them too: those of the rule, or those of one of its
variants (`<rule>_*`).  A variant that is gone is compared with the rules that are left.  Equations
are solved for a variable that is linear in them; the values are small, and often 0.

If the new conditions refuse the parameters, that is right only where the integrand, the result, or
an integral in it, as BASE states them, has no value for any x: a denominator that is 0, or a base that is 0 with an exponent
that contains a variable (`HoldsF` gives such a power no value).  If BASE proves the rule only with
integer powers (`Holds`), 0 has a value with every integer exponent >= 0.

This is a sample, not a proof: it finds parameters that are lost, and does not show that none are.
Rules with fewer than FEW samples are listed.
"""
from __future__ import annotations

import argparse
import random
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FEW = 20
ZERO = Fraction(0)
VALUES = [*map(Fraction, (-4, -3, -2, -1, 0, 0, 0, 1, 2, 3, 4)), Fraction(1, 2), Fraction(-1, 2), Fraction(3, 2),
          Fraction(-3, 2), Fraction(1, 3)]
POINTS = [Fraction(7, 11), Fraction(-23, 13), Fraction(41, 17)]
SIGNS = {".ne": "!=", ".eq": "==", ".gt": ">", ".ge": ">="}
TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|[()\[\],]|[^\s()\[\],"]+')
DEFINITION = re.compile(r"^def (\S+) : CRule(?: where| := \{ (\S+) with)\n((?:.+\n)*)", re.M)
FIELD = re.compile(r"^\s+(\w+) :=\s*((?:.|\n(?!  \w+ :=))*)", re.M)


class NoValue(Exception):
    """The expression has no value there."""


class Unknown(Exception):
    """This script cannot evaluate the expression."""


# Terms: a list for `(...)`, a tuple of terms for `[...]`, a string for a token.

def parse(text: str) -> list:
    stack: list[list] = [[]]
    for t in TOKEN.findall(text):
        if t in "([":
            stack.append([])
        elif t in ")]":
            x = stack.pop()
            stack[-1].append(items(x) if t == "]" else x[0] if len(x) == 1 else x)
        else:
            stack[-1].append(t)
    return stack[0]


def items(tokens: list) -> tuple:
    """The elements of a list, which commas separate."""
    out, cur = [], []
    for x in [*tokens, ","]:
        if x != ",":
            cur.append(x)
        elif cur:
            out.append(cur[0] if len(cur) == 1 else cur)
            cur = []
    return tuple(out)


def variables(t) -> set[str]:
    if not isinstance(t, (list, tuple)):
        return set()
    return {t[1].strip('"')} if len(t) == 2 and t[0] == ".var" else set().union(*map(variables, t))


def power(a: Fraction, e: Fraction, zero_base: bool) -> Fraction:
    """`a ^ e`; with `a = 0` it has a value only if `zero_base` holds and `e` is an integer >= 0."""
    if a == 0 and (e < 0 or e.denominator != 1 or not zero_base):
        raise NoValue
    if a == 1:
        return a
    if e.denominator != 1 or abs(e) > 12:
        raise Unknown
    return a ** int(e)


def product(a, b) -> Fraction:
    """A product with a factor 0 is 0 even if the value of the other factor is unknown."""
    try:
        x = a()
    except Unknown:
        if b() == 0:
            return ZERO
        raise
    try:
        return x * b()
    except Unknown:
        if x == 0:
            return ZERO
        raise


def unknown():
    raise Unknown


def expression(t, integer_powers: bool) -> str:
    """The term as Python code that reads the values of its variables from `env`."""
    if isinstance(t, list) and t[0] == ".int":
        return f"Fraction({t[1][0] if isinstance(t[1], list) else t[1]})"
    if isinstance(t, list) and t[0] == ".var":
        return f"env[{t[1]}]"
    if isinstance(t, list) and t[0] == ".pow":
        return (f"power({expression(t[1], integer_powers)}, {expression(t[2], integer_powers)}, "
                f"{integer_powers or not variables(t[2])})")
    if isinstance(t, list) and t[0] == ".app2" and t[1] in (".add", ".sub", ".mul"):
        a, b = expression(t[2], integer_powers), expression(t[3], integer_powers)
        if t[1] == ".mul" and "(" in (a + b).replace("Fraction(", ""):
            return f"product(lambda: {a}, lambda: {b})"
        return f"({a} { {'.add': '+', '.sub': '-', '.mul': '*'}[t[1]]} {b})"
    return "unknown()"


def condition(t, integer_powers: bool) -> str:
    if isinstance(t, list) and t[0] == ".or":
        return f"(holds(lambda env: {condition(t[1], integer_powers)}, env) or holds(lambda env: {condition(t[2], integer_powers)}, env))"
    if isinstance(t, list) and t[0] in SIGNS:
        return f"({expression(t[1], integer_powers)} {SIGNS[t[0]]} {expression(t[2], integer_powers)})"
    if isinstance(t, list) and t[0] in (".int", ".nint", ".rat"):
        test = {".int": ".denominator == 1", ".nint": ".denominator != 1", ".rat": " is not None"}[t[0]]
        return f"({expression(t[1], integer_powers)}{test})"
    return "unknown()"


def compiled(code: str):
    return eval(f"lambda env: {code}", globals())


def holds(c, env: dict[str, Fraction]) -> bool:
    """A condition; one without a value does not hold."""
    try:
        return c(env)
    except NoValue:
        return False


class Conditions:
    """The conditions of a rule, ready to be tried at many parameters."""

    def __init__(self, terms: tuple, integer_powers: bool = False):
        self.terms = terms
        self.tests = [compiled(condition(t, integer_powers)) for t in terms]
        self.equations = [(sorted(variables(t)), test, compiled(f"{expression(t[1], integer_powers)} - {expression(t[2], integer_powers)}"))
                          for t, test in zip(terms, self.tests) if isinstance(t, list) and t[0] == ".eq"]

    def hold(self, env: dict[str, Fraction]) -> bool:
        return all(holds(c, env) for c in self.tests)

    def sample(self, names: list[str], rng: random.Random) -> dict[str, Fraction] | None:
        """Parameters that satisfy the conditions, or None if this try fails."""
        env = {n: rng.choice(VALUES) for n in names}
        solved: set[str] = set()
        for vs, test, difference in rng.sample(self.equations, len(self.equations)):
            if holds(test, env):
                solved |= {rng.choice(vs)} if vs else set()
                continue
            for v in rng.sample(vs, len(vs)):
                if v in solved:
                    continue
                try:
                    f = [difference(env | {v: Fraction(k)}) for k in (0, 1, 2)]
                except (NoValue, Unknown):
                    continue
                if f[0] - 2 * f[1] + f[2] == 0 and f[0] != f[1]:
                    env[v] = f[0] / (f[0] - f[1])
                    solved.add(v)
                    break
            else:
                return None
        return env if self.hold(env) else None


def parts(t) -> list:
    """The powers in a term, where alone it can lack a value."""
    if not isinstance(t, (list, tuple)):
        return []
    return [p for u in t for p in parts(u)] + ([t] if isinstance(t, list) and t and t[0] == ".pow" else [])


def without_value(powers: list, env: dict[str, Fraction]) -> bool:
    """One of the powers has no value at any of the points."""
    for p in powers:
        missing = 0
        for x in POINTS:
            try:
                p(env | {"x": x})
            except NoValue:
                missing += 1
            except Unknown:
                pass
        if missing == len(POINTS):
            return True
    return False


def rules(texts: list[str]) -> dict[str, dict]:
    """The rules by id: their conditions, and the terms that must have a value."""
    by_name: dict[str, dict[str, str]] = {}
    for text in texts:
        for name, parent, body in DEFINITION.findall(text):
            fields = dict(FIELD.findall("\n" + body))
            if (parent := parent.split(".")[-1]) in by_name:
                own, inherited = fields.get("conditions", ""), by_name[parent]
                if more := re.match(r"\S+\.conditions \+\+\s*\[([\s\S]*)", own):
                    fields["conditions"] = inherited["conditions"].rstrip().removesuffix("]") + ", " + more[1]
                fields = inherited | fields
            by_name[name] = fields
    out = {}
    for name, fields in by_name.items():
        rule = re.match(r'"integration\.([^"]+)"', fields.get("id", ""))
        if rule and fields.get("conditions", "").startswith("["):
            out[rule[1]] = {"name": name, "conditions": parse(fields["conditions"])[0],
                            "read": [parse(fields.get(k, "")) for k in ("body", "result", "integrals")]}
    return out


def family(rule: str) -> str:
    """The rule without the suffix of a variant."""
    m = re.match(r".*?_r\d+(?!\d)", rule)
    return m[0] if m else rule


def compare(old: dict[str, dict], new: dict[str, dict], integer_powers: set[str], samples: int = 100
            ) -> tuple[list[tuple[str, dict[str, Fraction], list]], list[str], int]:
    """The rules that lose parameters, with one example and the conditions that refuse it; the rules
    with too few samples; and the number of rules compared."""
    lost, few, done = [], [], 0
    left: dict[str, list[str]] = {}
    for r in new:
        left.setdefault(family(r), []).append(r)
    for r in sorted(old):
        others = left.get(family(r), [])
        if not others or r in new and new[r]["conditions"] == old[r]["conditions"]:
            continue
        done += 1
        rng = random.Random(r)
        plain = old[r]["name"] in integer_powers
        before = Conditions(old[r]["conditions"], plain)
        after = [Conditions(new[o]["conditions"], plain) for o in others]
        powers = [compiled(expression(p, plain)) for t in old[r]["read"] for p in parts(t)]
        names = sorted(variables(old[r]["conditions"]) | set().union(*map(variables, old[r]["read"])) - {"x"})
        hits = 0
        for _ in range(40 * samples):
            try:
                env = before.sample(names, rng)
                kept = env is None or any(a.hold(env) for a in after)
            except Unknown:
                break
            hits += env is not None
            if not kept and not without_value(powers, env):
                c = after[others.index(r if r in others else family(r) if family(r) in others else others[0])]
                lost.append((r, env, [t for t, test in zip(c.terms, c.tests) if not holds(test, env)]))
                break
            if hits >= samples:
                break
        else:
            if hits < FEW:
                few.append(r)
            continue
        if hits < FEW and not (lost and lost[-1][0] == r):
            few.append(r)
    return lost, few, done


def show(t) -> str:
    """A term in ordinary notation."""
    if not isinstance(t, list):
        return str(t).strip('"')
    if t[0] == ".var" or t[0] == ".int" and not (isinstance(t[1], list) and len(t[1]) > 1):
        return show(t[1])
    if t[0] == ".app2":
        return f"({show(t[2])} { {'.add': '+', '.sub': '-', '.mul': '*'}.get(t[1], t[1])} {show(t[3])})"
    if t[0] == ".pow":
        return f"{show(t[1])}^{show(t[2])}"
    return f"{show(t[1])} { {**SIGNS, '.or': 'or'}[t[0]]} {show(t[2])}" if t[0] in (*SIGNS, ".or") else " ".join(map(show, t))


def git(*args: str) -> str:
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True, check=True).stdout


def report(base: str, samples: int = 100) -> bool:
    """Compare the rules in the files that changed since `base`, print what is found; True if none lost parameters."""
    files = {f for f in git("diff", "--no-renames", "--name-only", base, "--", "OSR/Rubi").splitlines()
             if re.search(r"/(?:Stated|Proofs)\w*\.lean$", f)}
    sections = {f.rsplit("/", 1)[0] for f in files}
    old, new, integer_powers = {}, {}, set()
    before = git("ls-tree", "-r", "--name-only", base, "--", *sorted(sections)).splitlines() if sections else []
    for s in sorted(sections):
        now = [str(p.relative_to(ROOT)) for p in (ROOT / s).glob("*.lean")]
        stated_first = lambda f: ("/Stated" not in f, f)
        texts = [git("show", f"{base}:{f}") if f in files else (ROOT / f).read_text(encoding="utf-8")
                 for f in sorted((f for f in before if f.startswith(s + "/")), key=stated_first) if f.endswith(".lean")]
        here = rules(texts)
        old |= here
        new |= rules([(ROOT / f).read_text(encoding="utf-8") for f in sorted(now, key=stated_first)])
        proved = {d.split(".")[-1] for t in texts for d in re.findall(r"^theorem (\S+)_(?:real|complex)\b", t, re.M)}
        integer_powers |= {r["name"] for r in here.values()
                           if r["name"] in proved and not {r["name"] + x for x in ("_fractional", "_v2fractional")} & proved}
    lost, few, done = compare(old, new, integer_powers, samples)
    print(f"{done} rules with other conditions compared; {len(few)} have fewer than {FEW} samples"
          + (f": {', '.join(few[:10])}{' ...' if len(few) > 10 else ''}" if few else ""))
    for r, env, refused in lost:
        print(f"  {r} allowed {', '.join(f'{k} = {v}' for k, v in env.items())}; now that fails {'; '.join(map(show, refused))}")
    return not lost


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("base", nargs="?", default="sharom/main")
    p.add_argument("--samples", type=int, default=100)
    a = p.parse_args()
    sys.exit(0 if report(git("merge-base", a.base, "HEAD").strip(), a.samples) else 1)
