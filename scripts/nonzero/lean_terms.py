"""Conditions of an export as Lean terms, and the proof that a rule follows from another record."""
from __future__ import annotations

import re

UNARY = {"ln": "ln", "exp": "exp", "sin": "sin", "cos": "cos", "tan": "tan", "sec": "sec",
         "csc": "csc", "cot": "cot", "sinh": "sinh", "cosh": "cosh", "tanh": "tanh",
         "coth": "coth", "sech": "sech", "csch": "csch", "arcsin": "arcsin", "arccos": "arccos",
         "arctan": "arctan", "arcsinh": "arcsinh", "arccosh": "arccosh", "arctanh": "arctanh",
         "abs": "abs", "unary_minus": "neg"}
BINARY = {"plus": "add", "minus": "sub", "times": "mul", "divide": "div", "root": "root"}
RELATIONS = {"neq": "ne", "eq": "eq", "gt": "gt", "geq": "ge"}


def expr(t: dict) -> str:
    k = t["kind"]
    if k == "OMI":
        n = int(t["integer"])
        return f"(.int {n})" if n >= 0 else f"(.int ({n}))"
    if k == "OMV":
        return f'(.var "{t["name"]}")'
    if k == "OMA":
        h, a = t["applicant"].get("name"), t["arguments"]
        if h == "power" and len(a) == 2:
            return f"(.pow {expr(a[0])} {expr(a[1])})"
        if h in BINARY and len(a) == 2:
            return f"(.app2 .{BINARY[h]} {expr(a[0])} {expr(a[1])})"
        if h in UNARY and len(a) == 1:
            return f"(.app1 .{UNARY[h]} {expr(a[0])})"
    raise ValueError(f"no Lean term for {str(t)[:80]}")


def cond(c: dict) -> str:
    h, a = c["applicant"]["name"], c["arguments"]
    if h in RELATIONS:
        return f"(.{RELATIONS[h]} {expr(a[0])} {expr(a[1])})"
    if h == "or":
        parts = [cond(z) for z in a]
        while len(parts) > 1:
            parts[-2:] = [f"(.or {parts[-2]} {parts[-1]})"]
        return parts[0]
    if h in ("in", "notin") and a[1].get("name") in ("Z", "Q"):
        return f"(.{'n' if h == 'notin' else ''}{'int' if a[1]['name'] == 'Z' else 'rat'} {expr(a[0])})"
    raise ValueError(f"no Lean term for {str(c)[:80]}")


def symbolic_power(c: str) -> bool:
    """Whether a term has a power whose exponent is not a number."""
    for m in re.finditer(r"\(\.pow ", c):
        depth, k = 0, m.end()
        while True:
            depth += {"(": 1, ")": -1}.get(c[k], 0)
            k += 1
            if depth == 0:
                break
        if not c[k:].startswith(" (.int "):
            return True
    return False


def follows(rule: str, theorem: str, other: str, fractional: bool, domain: str,
            new: list, use: list, name: str, mine: list = (), theirs: list = ()) -> str:
    """The Lean theorem `name`: `rule` holds because `other` does (`theorem`).  `new` are the
    conditions of `other` that `rule` lacks, `use` the conditions of `rule` that imply them.
    `mine` and `theirs` are the definitions that `rule` and `other` are built from."""
    family = "HoldsF" if fractional else "Holds"
    head = (f"theorem {name} : {rule}.{family} .{domain} :=\n"
            f"  OSR.Calculus.CRule.{family}.{domain}_of (r := {other}) rfl [{', '.join(new)}]\n"
            f"    (by simp [{', '.join(dict.fromkeys([rule, other, *mine, *theirs]))}])")
    if not new:
        return head + f" (by simp)\n    {theorem}\n"
    holds = "OSR.FractionalPower.CondF" if fractional else "OSR.Cond.Holds"
    ev = ("OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, "
          "OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one"
          if fractional else "OSR.Defined, OSR.eval, " + ", ".join(
              f"OSR.Calculus.intValue?_{k}" for k in ("zero", "one", "neg_one", "ofNat", "neg_ofNat")))
    # a power with a symbolic exponent: name the integers that the conditions give
    symbolic = any(symbolic_power(c) for c in new)
    integers = [k for k, c in enumerate(use) if symbolic and c.startswith("(.int ")]
    last = ["assumption", "exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)",
            "exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)",
            "exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)", "grind"]
    if domain == "complex":
        last.append("(intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; "
                    "norm_num at e1 e2; grind)")
    lines = [head + " (by", "      intro env h"]
    for k, c in enumerate(use):
        lines.append(f"      have h{k} := h {c} (by simp [{', '.join(dict.fromkeys([rule, *mine]))}])")
    at = " ".join(f"h{k}" for k in range(len(use)))
    for k in integers:
        lines.append(f"      obtain ⟨-, n{k}, h{k}⟩ := h{k}")
        lines.append(f"      replace h{k} := (OSR.intValue?_eq _ _).1 h{k}")
        lines.append(f"      norm_num [{ev}, OSR.Interp.{domain}] at h{k}")
    if integers:
        ev += (", OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, "
               "OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, "
               "OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, "
               "OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, " + ", ".join(
                   f"h{k}" for k in integers))
        at = " ".join(f"h{k}" for k in range(len(use)) if k not in integers)
        last.insert(1, "exact zpow_ne_zero _ (by assumption)")
        last.insert(2, "exact zpow_ne_zero _ (by norm_num)")
        last.insert(3, "exact ⟨_, rfl⟩")
    lines.append(f"      norm_num [{holds}, {ev}, OSR.Interp.{domain}] at {at} ⊢ <;>")
    lines.append("        (repeat' apply And.intro) <;> first" + "".join(f"\n        | {t}" for t in last) + ")")
    return "\n".join(lines) + f"\n    {theorem}\n"
