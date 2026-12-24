"""The conditions that a variant of a rule adds to the statement of the rule, in words.

Read by scripts/status_inventory.py. A record of the export whose findings say "strengthened:" is a
variant with a further condition. It is compared with the record it is a variant of: the conditions
that this record does not have, and that do not follow from one of its conditions by a simple step,
are the extra ones. A step that `follows` does not know leaves a condition in the list, so the list
can name a condition that is implied, but it does not hide one that is not.

A rule whose own statement has a condition that does not follow from RUBI's tests
(data/condition-ranges.tsv, test "added") has a finding "added: ..." for each: that is an extra
condition too, so such a rule is not proved as RUBI writes it.

Points left out (`osr1#away_from_zeros`, `osr1#off_cut_real`, `osr1#off_cut_real_thin`,
`osr1#off_cut_complex`) are no
conditions on the parameters; the page shows them on their own.
"""

from __future__ import annotations

import json
import re

LEFT_OUT = {"away_from_zeros", "off_cut_real", "off_cut_real_thin", "off_cut_complex"}
RELATIONS = {"neq": "≠", "eq": "=", "gt": ">", "geq": "≥", "lt": "<", "leq": "≤",
             "in": "∈", "notin": "∉", "or": "or", "and": "and"}
SETS = {"Z": "ℤ", "N": "ℕ", "Q": "ℚ", "R": "ℝ", "C": "ℂ"}
CONSTANTS = {"pi": "π", "e": "e", "i": "i", "infinity": "∞"}
SUM, PRODUCT, POWER, ATOM = 1, 2, 3, 4


def is_strengthened(rule: dict) -> bool:
    return any(f.startswith("strengthened:") for f in rule.get("findings") or [])


def head(x: dict) -> str:
    """The name of the symbol that `x` applies, or ""."""
    a = x.get("applicant") or {}
    return a.get("name", "") if a.get("kind") == "OMS" else ""


def key(x) -> str:
    return json.dumps(x, sort_keys=True)


def is_zero(x: dict) -> bool:
    return x.get("kind") == "OMI" and int(x["integer"]) == 0


def base_of(rule: dict, by_id: dict[str, dict]) -> dict | None:
    """The record that `rule` strengthens: the longest prefix of its id that is not itself
    strengthened and is for the same rule."""
    parts = rule["id"].split("_")
    for n in range(len(parts) - 1, 0, -1):
        b = by_id.get("_".join(parts[:n]))
        if b and b.get("legacy_id") == rule.get("legacy_id") and not is_strengthened(b):
            return b
    return None


def follows(c: dict, known: set[str]) -> bool:
    """Whether `c` is one of the `known` conditions or follows from one: a disjunction from one of its
    parts, a conjunction from all, x ≠ 0 from x > 0, and u v ≠ 0 from u ≠ 0 and v ≠ 0."""
    if key(c) in known:
        return True
    h, args = head(c), c.get("arguments") or []
    if h == "or":
        return any(follows(a, known) for a in args)
    if h == "and":
        return all(follows(a, known) for a in args)
    if h in ("neq", "geq") and len(args) == 2 and is_zero(args[1]):
        def with_(name: str, x: dict) -> dict:
            return {**c, "applicant": {**c["applicant"], "name": name}, "arguments": [x, args[1]]}

        if key(with_("gt", args[0])) in known:
            return True
        if h == "neq":
            x = args[0]
            if x.get("kind") == "OMI":
                return not is_zero(x)
            if head(x) == "times":
                return all(follows(with_("neq", y), known) for y in x["arguments"])
    return False


def extra_conditions(rule: dict, base: dict) -> list[dict]:
    known = {key(c) for c in base.get("conditions") or []}
    return [c for c in rule.get("conditions") or [] if head(c) not in LEFT_OUT and not follows(c, known)]


def text(x: dict, level: int = 0) -> str:
    """An OpenMath term as plain text; parentheses if it binds less than `level`."""
    s, own = _text(x)
    return f"({s})" if own < level else s


def _text(x: dict) -> tuple[str, int]:
    kind = x.get("kind")
    if kind == "OMI":
        n = int(x["integer"])
        return (str(n), ATOM) if n >= 0 else (f"-{-n}", SUM)
    if kind == "OMV":
        return x["name"], ATOM
    if kind == "OMS":
        return SETS.get(x["name"]) or CONSTANTS.get(x["name"], x["name"]), ATOM
    if kind == "OMBIND":
        return text(x["object"]), ATOM
    if kind != "OMA":
        raise ValueError(f"no text for {json.dumps(x)[:200]}")
    h, args = head(x), x["arguments"]
    if h in ("or", "and"):
        return f" {h} ".join(text(a, PRODUCT) if head(a) in ("or", "and") else text(a) for a in args), SUM
    if h in RELATIONS:
        return f"{text(args[0])} {RELATIONS[h]} {text(args[1])}", SUM
    if h in ("differentiable", "nonconstant"):
        u, where = split_domain(args[0])
        what = "is differentiable" if h == "differentiable" else "is not constant near any point"
        return f"{text(u)} {what}" + (f" where {text(where)} has a value" if where else ""), SUM
    if h == "open_domain":
        return f"{text(args[0])} has a value near every x where it has one", SUM
    if h == "defined_near":
        u, g = (a.get("object", a) if a.get("kind") == "OMBIND" else a for a in args)
        name = text(u).split("(")[0]
        return (f"{name}(y) has a value for every y near {text(g)} where {name}({text(g)}) has a value near x"), SUM
    if h == "plus":
        out = text(args[0], SUM)
        for a in args[1:]:
            t = text(a, SUM)
            out += f" - {t[1:].lstrip()}" if t.startswith("-") else f" + {t}"
        return out, SUM
    if h == "minus":
        return f"{text(args[0], SUM)} - {text(args[1], PRODUCT)}", SUM
    if h == "unary_minus":
        return f"-{text(args[0], PRODUCT)}", SUM
    if h == "times":
        flat = list(args)
        while head(flat[0]) == "times":
            flat = flat[0]["arguments"] + flat[1:]
        sign = ""
        if len(flat) > 1 and flat[0].get("kind") == "OMI" and int(flat[0]["integer"]) == -1:
            sign, flat = "-", flat[1:]
        return sign + " ".join(text(a, PRODUCT) for a in flat), SUM if sign else PRODUCT
    if h == "divide":
        return f"{text(args[0], PRODUCT)}/{text(args[1], POWER)}", PRODUCT
    if h == "power":
        return f"{text(args[0], ATOM)}^{text(args[1], ATOM)}", POWER
    if h == "root":
        n = args[1]
        return (f"√({text(args[0])})" if n.get("integer") in (2, "2") else
                f"root({text(args[0])}, {text(n)})"), ATOM
    name = h or text(x["applicant"], ATOM)
    return f"{name}({', '.join(text(a) for a in args)})", ATOM


def split_domain(x: dict) -> tuple[dict, dict | None]:
    """`u + 0 g` is `u` with a value only where `g` has one: (u, g). Else (x, None)."""
    x = x.get("object", x) if x.get("kind") == "OMBIND" else x
    args = x.get("arguments") or []
    if head(x) == "plus" and len(args) == 2 and head(args[1]) == "times":
        zero, g = args[1]["arguments"][0], args[1]["arguments"][1:]
        if is_zero(zero) and len(g) == 1:
            return args[0], g[0]
    return x, None


def added_text(rule: dict, domain: str) -> str:
    """The conditions of the statement of a rule that do not follow from RUBI's tests, in the domain
    "R" or "C"; from the findings that scripts/state_rubi_rules.py writes."""
    out = []
    for f in rule.get("findings") or []:
        if f.startswith(("added: ", "added over ")):
            m = re.fullmatch(r"added(?: over ([ℝℂ]))?: (.*), RUBI's rule (?:fails|has no value|can fail|can have no value) without it", f)
            if not m:
                raise ValueError(f"{rule['id']}: {f}")
            if m[1] in (None, {"R": "ℝ", "C": "ℂ"}[domain]):
                out.append(m[2])
    return "; ".join(out)


def extra_text(rule: dict, by_id: dict[str, dict], domain: str) -> str:
    """The conditions that `rule` asks for and RUBI's rule does not, or "" if there are none."""
    if not is_strengthened(rule):
        return added_text(rule, domain)
    base = base_of(rule, by_id)
    if base is None:
        raise ValueError(f"{rule['id']}: strengthened, but of no record")
    own = "; ".join(dict.fromkeys(text(c) for c in extra_conditions(rule, base)))
    return "; ".join(filter(None, [added_text(base, domain), own]))
