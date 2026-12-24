#!/usr/bin/env python3
"""Status inventory of Rubi's integration rules in OSR.

Reads an export directory written by `just export` (`integration.osr.json`
and `integration.report.json`), the vendored Rubi rule lists in `data/`, and
`data/tracking-issues.json`, and writes `site/data.json` (the status page's
data), `STATUS.md`, and the status block of `README.md`. With `--issues DIR`
it also writes one tracking-issue body per chapter.

    python3 scripts/status_inventory.py EXPORT_DIR [--rules TSV] [--release-rules TSV]
        [--commit REV] [--issue-map FILE] [--issues DIR]

Rules are identified across the rule list (`data/rubi-rules.tsv`) and the
Rubi 4.17.3.0 release (`data/rubi-release-rules.tsv`) by their pattern,
conditions, and result after normalization (`Star` read as `Multiply`, `Add`
and `Multiply` flattened, commutative arguments sorted, conditions compared
as a set, pattern variables renamed in order of first appearance). Each
distinct rule of either list is one row, placed at its section and number
in the release where the release has it, else at its 4.16.1 or list locator;
the row keeps every other locator. Release entries in Lean (`rubi@<commit>:`
legacy ids) count for their row like any other record.

A row gets one status per domain, the best over the v1 records of all its
locators (the rule as transcribed and its strengthened, corrected, or
generalized variants, except those that `data/special-case-variants.tsv`
lists, which cover only a special case of the rule): proved > proved with a
provisional mapping > proved under an extension (e.g. `fractional_powers/1`,
from `integration.<name>.json` in the export directory) > unproved >
unsupported > refuted, except that a counterexample under an extension makes a
row refuted where its best v1 status is unproved (the v1 statement says nothing
at non-integer exponents). Rows refuted under an extension are also counted as
such. A rule that uses the imaginary unit, or that `data/no-instance.tsv` or
`data/no-common-domain.tsv` lists, is "not applicable" where it would be unsupported. A complex refutation
listed in `data/complex-special-points.tsv` counts as "refuted, but may hold at
ordinary points" (ranked just above refuted). Rows without a record are
"unsupported" if the report lists them as not migrated with a reason starting
"unsupported" (they use a symbol or construct OSR has no semantics for),
"non-integer powers, not yet stated" if it lists them otherwise, and "not
started" if it does not list them. Rows with an extension proof are also
counted as such, whatever their status.

Output is deterministic for the same inputs. Standard library only.
"""

from __future__ import annotations

import argparse
import gc
import collections
from collections.abc import Callable
from fractions import Fraction
import hashlib
import json
import pathlib
import re
import sys

from extra_conditions import extra_text

REPO_URL = "https://github.com/Sharom-Labs/OSR-Lean"
SITE_URL = "https://sharom-labs.github.io/OSR-Lean/"
CLAIM_URL = "https://github.com/Sharom-Labs/OSR-Lean/issues/new?template=claim-unit.yml"
CONTRIBUTING_URL = REPO_URL + "/blob/main/CONTRIBUTING.md"
ROOT = pathlib.Path(__file__).resolve().parent.parent

# Status codes used in data.json, best first within a domain.
# A v1 proof reads powers only at integer exponents. "p"/"pv" need a proof
# that covers every exponent: a v1 record whose exponents are all integers
# (`exponent_class`), or a proof under the non-integer power extension
# (`integration.<name>.json` beside the v1 files). Other v1 proofs give
# "i"/"iv", proved for integer exponents only. "pd" is a proof over ℝ of a rule that leaves out a
# branch cut (`CRule.offCutReal`) that is an interval there, so the rule covers a part of the line.
LABELS = {
    "p": "fully proved",
    "pv": "fully proved, mapping provisional",
    "i": "proved for integer exponents only",
    "iv": "proved for integer exponents only, mapping provisional",
    "pd": "proved on part of the domain",
    "u": "unproved",
    "x": "unsupported",
    "na": "not applicable",
    "r": "refuted",
    "b": "refuted, but may hold at ordinary points",
    "nm": "non-integer powers, not yet stated",
    "ns": "not started",
}
RANK = {"p": 7, "pv": 6, "i": 5, "iv": 4, "pd": 3.5, "u": 3, "x": 2, "na": 1.8, "b": 1.5, "r": 1}
ORDER = ["p", "pv", "i", "iv", "pd", "r", "b", "u", "x", "na", "nm", "ns"]
INTEGER_ONLY = {"p": "i", "pv": "iv"}
KINDS = {"r": "4.17.3.0", "o": "4.16.1", "l": "list"}
DOMAINS = {"real": "R", "complex": "C"}
SYMBOL = {"R": "ℝ", "C": "ℂ"}

LEGACY = re.compile(r"rubi(@[0-9a-f]+)?:(.*?)(?:\.m)?:(\d+)$")


def fmt(n: int) -> str:
    return f"{n:,}"


def parse_legacy(legacy: str | None):
    """Return (section path, rule number, from the release) or None."""
    m = LEGACY.match(legacy or "")
    if not m:
        return None
    return m.group(2), int(m.group(3)), m.group(1) is not None


def section_key(path: str):
    """Sort key: chapter, numeric section number, then title."""
    last = path.rsplit("/", 1)[-1]
    num, _, title = last.partition(" ")
    return tuple(int(x) for x in num.split(".") if x.isdigit()), title


def split_section(path: str):
    last = path.rsplit("/", 1)[-1]
    num, _, title = last.partition(" ")
    return num, title


def chapter_of(path: str):
    head = path.split("/", 1)[0]
    num, _, title = head.partition(" ")
    return int(num), title


# ------------------------------------------------------------ rule identity

_TOKEN = re.compile(r"\s*([\[\]{},]|[^\[\]{},\s]+)")
_PATTERN_VAR = re.compile(r"([A-Za-z][A-Za-z0-9]*)([_.]+)")
_NAME = re.compile(r"([A-Za-z][A-Za-z0-9]*)([_.]*)")
_COMMUTATIVE = {"Add", "Multiply", "And", "Or", "List"}


def parse_full_form(text: str):
    """Parse the FullForm of data/*.tsv into nested lists [head, args...]."""
    toks = _TOKEN.findall(text)
    pos = 0

    def atom(t):
        if re.fullmatch(r"-?\d+", t):
            return int(t)
        if re.fullmatch(r"-?\d+\.\d*(e-?\d+)?", t):
            return float(t)
        return t

    def expr():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t == "{":
            head, close = "List", "}"
        else:
            head = atom(t)
            if pos >= len(toks) or toks[pos] != "[":
                return head
            pos += 1
            close = "]"
        out = [head]
        if toks[pos] == close:
            pos += 1
            return out
        while True:
            out.append(expr())
            t = toks[pos]
            pos += 1
            if t == close:
                return out

    e = expr()
    if pos != len(toks):
        raise ValueError(f"trailing input in {text[:80]!r}")
    return e


def _key(e) -> str:
    return json.dumps(e, separators=(",", ":"))


def _normalize(e, rename=None, erase=False):
    """Read Star as Multiply, flatten Add and Multiply, sort commutative
    arguments, and rename (or erase) pattern-variable names."""
    if isinstance(e, list):
        head = "Multiply" if e[0] == "Star" else e[0]
        args = [_normalize(a, rename, erase) for a in e[1:]]
        if head in ("Add", "Multiply"):
            flat = []
            for a in args:
                flat += a[1:] if isinstance(a, list) and a and a[0] == head else [a]
            args = flat
        if head in _COMMUTATIVE:
            args.sort(key=_key)
        return [head] + args
    if isinstance(e, str) and rename is not None:
        m = _NAME.fullmatch(e)
        if m and m.group(1) in rename:
            return ("V" if erase else rename[m.group(1)]) + m.group(2)
    return e


def canonical_rule(pattern: str, conditions: str, result: str):
    """Two canonical forms of a rule: with its own variable names, and with
    pattern variables renamed v0, v1, ... in order of first appearance."""
    P, C, R = (parse_full_form(t) for t in (pattern, conditions, result))
    names: list[str] = []

    def collect(e):
        if isinstance(e, list):
            for a in e:
                collect(a)
        elif isinstance(e, str) and e != "x_symbol":
            m = _PATTERN_VAR.fullmatch(e)
            if m and m.group(1) not in names:
                names.append(m.group(1))

    collect(P)
    same = {n: n for n in names}
    order: list[str] = []

    def walk(e):
        if isinstance(e, list):
            head = "Multiply" if e[0] == "Star" else e[0]
            args = e[1:]
            if head in ("Add", "Multiply"):
                flat = []
                for a in args:
                    h = a[0] if isinstance(a, list) and a else None
                    flat += a[1:] if h == head or (head == "Multiply" and h == "Star") else [a]
                args = flat
            if head in _COMMUTATIVE:
                args = sorted(args, key=lambda a: (_key(_normalize(a, same, True)), _key(a)))
            for a in args:
                walk(a)
        elif isinstance(e, str) and e != "x_symbol":
            m = _PATTERN_VAR.fullmatch(e)
            if m and m.group(1) not in order:
                order.append(m.group(1))

    walk(P)
    renamed = {n: f"v{i}" for i, n in enumerate(order)}
    return tuple(tuple(_key(_normalize(t, r)) for t in (P, C, R)) for r in (same, renamed))


# Canonical forms of each vendored rule list, with the SHA-256 of the list and of this script
# they were computed from: computing them takes about ten seconds, and the lists rarely change.
RULE_CACHE = ROOT / ".lake" / "status-rules"


def load_rules(tsv: pathlib.Path):
    """Rules of a vendored list: (section path, rule number, Rubi version, canonical forms)."""
    h = hashlib.sha256(tsv.read_bytes())
    h.update(pathlib.Path(__file__).read_bytes())
    cache = RULE_CACHE / f"{tsv.stem}.json"
    try:
        stored = json.loads(cache.read_text(encoding="utf-8"))
        if stored["key"] == h.hexdigest():
            return [(p, n, v, tuple(tuple(f) for f in forms)) for p, n, v, forms in stored["rules"]]
    except (OSError, ValueError, KeyError, TypeError):
        pass
    out = compute_rules(tsv)
    try:
        RULE_CACHE.mkdir(parents=True, exist_ok=True)
        tmp = cache.with_suffix(".tmp")
        tmp.write_text(json.dumps({"key": h.hexdigest(), "rules": out}), encoding="utf-8")
        tmp.replace(cache)
    except OSError:
        pass
    return out


def compute_rules(tsv: pathlib.Path):
    """`load_rules` without the cache."""
    out = []
    with tsv.open(encoding="utf-8") as f:
        header = f.readline().rstrip("\n").split("\t")
        col = {name: i for i, name in enumerate(header)}
        for line in f:
            c = line.rstrip("\n").split("\t")
            out.append((c[col["section"]], int(c[col["rule"]]), c[col["rubi_version"]],
                        canonical_rule(c[col["pattern"]], c[col["conditions"]], c[col["result"]])))
    return out


# ------------------------------------------------------ exponent coverage
#
# A v1 proof reads `arith1#power` only at integer exponents. A record covers
# every exponent only if each exponent in its pattern and replacement is an
# integer for every instance its conditions allow, and no `arith1#root` has a
# symbolic index.

def _op(x: dict):
    a = x.get("applicant", {})
    return f"{a.get('cd')}#{a.get('name')}" if a.get("kind") == "OMS" else None


def lin(e):
    """`e` as a linear form (coefficients by variable, constant), or None."""
    k = e.get("kind")
    if k == "OMI":
        return {}, Fraction(int(e["integer"]))
    if k == "OMV":
        return {e["name"]: Fraction(1)}, Fraction(0)
    if k != "OMA":
        return None
    op = _op(e)
    parts = [lin(a) for a in e["arguments"]]
    if any(p is None for p in parts):
        return None
    if op in ("arith1#plus", "arith1#minus", "arith1#unary_minus"):
        signs = [1] * len(parts)
        if op == "arith1#minus":
            signs = [1, -1]
        elif op == "arith1#unary_minus":
            signs = [-1]
        co, c0 = {}, Fraction(0)
        for sign, (c, k0) in zip(signs, parts):
            for v, q in c.items():
                co[v] = co.get(v, 0) + sign * q
            c0 += sign * k0
        return {v: q for v, q in co.items() if q}, c0
    if op == "arith1#times":
        scalar, linear = Fraction(1), None
        for c, k0 in parts:
            if c:
                if linear is not None:
                    return None
                linear = (c, k0)
            else:
                scalar *= k0
        if linear is None:
            return {}, scalar
        return {v: q * scalar for v, q in linear[0].items() if q * scalar}, linear[1] * scalar
    if op == "arith1#power":
        (cb, kb), (ce, ke) = parts
        if cb or ce or ke.denominator != 1 or (kb == 0 and ke < 0):
            return None
        return {}, kb ** int(ke)
    return None


def _sub(a, b):
    co = dict(a[0])
    for v, q in b[0].items():
        co[v] = co.get(v, 0) - q
    return {v: q for v, q in co.items() if q}, a[1] - b[1]


def _solve(form, known: set, member: bool) -> set:
    """Variables forced to be integers by `form ∈ ℤ` (member) or `form = 0`:
    one unknown variable `v` with coefficient `c`, where `form - c v` over `c`
    has integer coefficients on known integers and an integer constant (and,
    for membership, `1 / c` is an integer)."""
    if form is None:
        return set()
    co, c0 = form
    unknown = [v for v in co if v not in known]
    if len(unknown) != 1:
        return set()
    c = co[unknown[0]]
    if member and (1 / c).denominator != 1:
        return set()
    if (c0 / c).denominator != 1 or any((q / c).denominator != 1 for v, q in co.items() if v in known):
        return set()
    return set(unknown)


def _forces(c: dict, known: set) -> set:
    op = _op(c) if c.get("kind") == "OMA" else None
    args = c.get("arguments", [])
    if op == "set1#in" and args[1].get("kind") == "OMS" and args[1].get("name") == "Z":
        return _solve(lin(args[0]), known, True)
    if op == "relation1#eq":
        a, b = lin(args[0]), lin(args[1])
        return _solve(_sub(a, b) if a is not None and b is not None else None, known, False)
    if op == "logic1#and":
        out = set()
        for _ in range(len(args) + 1):
            new = set().union(*(_forces(d, known | out) for d in args)) - known
            if new <= out:
                break
            out |= new
        return out
    if op == "logic1#or":
        sets = [_forces(d, known) for d in args]
        return set.intersection(*sets) if sets else set()
    return set()


def integer_facts(conditions: list):
    """Variables the conditions force to be integers, and the linear forms
    they assert to be integers."""
    known: set = set()
    while True:
        new = set().union(*(_forces(c, known) for c in conditions)) - known if conditions else set()
        if not new:
            break
        known |= new
    asserted = []
    for c in conditions:
        if c.get("kind") == "OMA" and _op(c) == "set1#in" and c["arguments"][1].get("name") == "Z":
            form = lin(c["arguments"][0])
            if form is not None:
                asserted.append(form)
    return known, asserted


def is_integer(e: dict, known: set, asserted: list) -> bool:
    form = lin(e)
    if form is not None:
        for base in [({}, Fraction(0))] + asserted:
            co, c0 = _sub(form, base)
            if c0.denominator == 1 and all(v in known and q.denominator == 1 for v, q in co.items()):
                return True
    k = e.get("kind")
    if k == "OMV":
        return e["name"] in known
    if k != "OMA":
        return k == "OMI"
    op, args = _op(e), e["arguments"]
    if op in ("arith1#plus", "arith1#times", "arith1#minus", "arith1#unary_minus"):
        return all(is_integer(a, known, asserted) for a in args)
    if op == "arith1#power":
        return (is_integer(args[0], known, asserted) and args[1].get("kind") == "OMI"
                and int(args[1]["integer"]) >= 0)
    return False


def exponent_class(rule: dict) -> str:
    """"literal": every exponent is a constant integer; "forced": symbolic
    exponents that the conditions force to be integers; "free": some exponent
    or root index may be a non-integer."""
    known, asserted = integer_facts(rule.get("conditions") or [])
    found = {"symbolic": False, "free": False}

    def walk(x):
        if isinstance(x, list):
            for y in x:
                if isinstance(y, (list, dict)):
                    walk(y)
            return
        if not isinstance(x, dict):
            return
        if x.get("kind") == "OMA":
            op, args = _op(x), x["arguments"]
            if op == "arith1#power" or op == "arith1#root":
                ex = args[1]
                form = lin(ex)
                if form is None or form[0] or form[1].denominator != 1:
                    found["symbolic"] = True
                    if op == "arith1#root" or not is_integer(ex, known, asserted):
                        found["free"] = True
        for v in x.values():
            if isinstance(v, (list, dict)):
                walk(v)

    walk(rule.get("pattern"))
    walk(rule.get("replacement"))
    return "free" if found["free"] else ("forced" if found["symbolic"] else "literal")


def record_status(v: dict) -> str:
    s = v["status"]
    if s == "proved":
        return "p" if v.get("certified") else "pv"
    return {"counterexample": "r", "unproved": "u", "unsupported": "x"}[s]


def load_no_instance(path: pathlib.Path = ROOT / "data" / "no-instance.tsv") -> set[tuple[str, str]]:
    """The (rule id, domain) pairs whose conditions leave no point where the integrand is defined."""
    lines = path.read_text(encoding="utf-8").splitlines()
    return {tuple(x.split("\t")[:2]) for x in lines if x and not x.startswith("#")}


def load_reasons(path: pathlib.Path) -> dict[tuple[str, str], str]:
    """(rule id, domain) -> the reason, from a file with these three columns."""
    lines = path.read_text(encoding="utf-8").splitlines()
    rows = [x.split("\t") for x in lines if x and not x.startswith("#")][1:]
    return {(i, d): why for i, d, why in rows}


def load_special_cases(path: pathlib.Path = ROOT / "data" / "special-case-variants.tsv") -> dict[str, str]:
    """The variants that cover only a special case of their rule: variant id -> the case."""
    lines = path.read_text(encoding="utf-8").splitlines()
    return dict(x.split("\t") for x in lines if x and not x.startswith("#"))


def check_examined(rule: dict, status: dict[str, str]) -> None:
    """A rule proved in a domain needs an outcome there for each of its added conditions: without one
    the page can not say whether it is proved as RUBI writes it (data/condition-ranges.tsv, "added")."""
    for d, name in (("R", "ℝ"), ("C", "ℂ")):
        if status.get(d) in ("p", "pv", "pd") and any(
                f.startswith(f"range over {name}: not examined") for f in rule.get("findings") or []):
            raise ValueError(f"{rule['id']}: proved over {name}, but an added condition is \"not examined\" there")


def only_with(counted: list[dict], extra: dict[tuple[str, str], str], d: str) -> str:
    """The extra conditions that every proof of a rule in the domain `d` asks for, or "" if one of
    them is for the rule as RUBI writes it."""
    proofs = [extra.get((r["id"], d), "") for r in counted if r.get(d) in ("p", "pv", "pd")]
    return "; or: ".join(dict.fromkeys(proofs)) if proofs and all(proofs) else ""


def variant_only(counted: list[dict], extra: dict[tuple[str, str], str], d: str) -> bool:
    """Whether the rule itself is proved on part of the domain, and only a variant with an extra
    condition on all of it."""
    asks = [(r.get(d), extra.get((r["id"], d), "")) for r in counted]
    return ("pd", "") in asks and all(more for status, more in asks if status in ("p", "pv"))


def load_ranges(path: pathlib.Path = ROOT / "data" / "condition-ranges.tsv") -> dict[str, dict[str, str]]:
    """Rule id -> {"R": "exact" or "sufficient", "C": ...}, from its row for the whole rule.
    "sufficient, no sample outside" counts as "sufficient"."""
    out = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        c = line.split("\t")
        if line and not line.startswith("#") and c[1] == "*":
            out[c[0]] = {d: v.split(",")[0] for d, v in zip("RC", c[3:5]) if v != "-"}
    return out


def uses_symbol(x, cd: str, name: str) -> bool:
    if isinstance(x, dict):
        return (x.get("cd") == cd and x.get("name") == name) or any(uses_symbol(v, cd, name) for v in x.values())
    return isinstance(x, list) and any(uses_symbol(v, cd, name) for v in x)


def on_part_of_domain(rule: dict, status: str) -> str:
    """The status over ℝ: "pd" for a proof of a rule that leaves out the points where a function of
    its result has no real value."""
    if status in ("p", "pv") and uses_symbol(rule.get("conditions"), "osr1", "off_cut_real"):
        return "pd"
    return status


def load_special_points(path: pathlib.Path = ROOT / "data" / "complex-special-points.tsv") -> set[tuple[str, str]]:
    """The (rule id, semantics) pairs whose complex refutation is counted as "b"."""
    lines = path.read_text(encoding="utf-8").splitlines()
    return {tuple(x.split("\t")[:2]) for x in lines if x and not x.startswith("#")}


def excluded_points(rule: dict) -> str:
    """`where c + d x ≠ 0` for a rule that leaves out points (written by scripts/Export.lean)."""
    for f in rule.get("findings") or []:
        if m := re.match(r"excluded points: stated (where .*?);", f):
            return m[1]
    return ""


def branch_cuts(rule: dict, status: dict) -> str:
    """`where 1 - c x is not 0 or a negative real number` for a rule that leaves out a branch cut
    (written by scripts/Export.lean), for each domain in which the rule is proved."""
    out = []
    for f in rule.get("findings") or []:
        if (m := re.match(r"branch cut over ([RC]): stated (where .*?);", f)) and status[m[1]] in (
                "p", "pv", "pd"):
            out.append(f"over {SYMBOL[m[1]]} {m[2]}")
    return ", and ".join(out)


def first_finding(rule: dict) -> str:
    f = rule.get("findings") or ""
    if isinstance(f, list):
        f = f[0] if f else ""
    f = " ".join(str(f).split())
    return f if len(f) <= 280 else f[:277] + "…"


def load_extensions(export_dir: pathlib.Path) -> list[dict]:
    """Extension record files of the Integration export, e.g. integration.fractional_powers.json."""
    out = []
    for f in sorted(export_dir.glob("integration.*.json")):
        if f.name in ("integration.osr.json", "integration.report.json") or ".report." in f.name:
            continue
        data = json.loads(f.read_text(encoding="utf-8"))
        if isinstance(data, dict) and "extension" in data and "records" in data:
            out.append(data)
    return out


def extension_name(data: dict) -> str:
    names = {v.get("extension") for rec in data["records"] for v in rec["verification"]} - {None}
    if len(names) != 1:
        sys.exit(f"extension file with {len(names)} extension names: {sorted(map(str, names))}")
    return names.pop()


def build(export: dict, report: dict, rules: list, release_rules: list, issue_map: dict, commit: str,
          extensions: list | None = None):
    # Every rule of both lists is a node addressed by a locator (kind, path, n):
    # "r" for the release, "o" for a rule of the list from Rubi 4.16.1, "l" for
    # a later rule of the list, numbered by the list.
    locs: list[tuple[str, str, int]] = []
    node_forms = []
    by_key = {False: {}, True: {}}  # from the release? -> (path, n) -> node
    for is_release, items in ((False, rules), (True, release_rules)):
        for path, n, version, forms in items:
            kind = "r" if is_release else ("o" if version == "4.16.1" else "l")
            by_key[is_release][(path, n)] = len(locs)
            locs.append((kind, path, n))
            node_forms.append(forms)

    # Nodes with equal canonical forms (exact, or after renaming pattern
    # variables) state the same rule.
    parent = list(range(len(locs)))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    seen: dict[str, int] = {}
    for i, forms in enumerate(node_forms):
        for form in forms:
            if form in seen:
                a, b = find(i), find(seen[form])
                if a != b:
                    parent[max(a, b)] = min(a, b)
            else:
                seen[form] = i

    # Records and not-migrated report entries, by node.
    recs_of = collections.defaultdict(list)
    unknown = []
    exponent_classes = {"R": collections.Counter(), "C": collections.Counter()}
    special, no_instance = load_special_points(), load_no_instance()
    no_common = load_reasons(ROOT / "data" / "no-common-domain.tsv")
    ranges = load_ranges()
    excluded = {i.removeprefix("integration."): case for i, case in load_special_cases().items()}
    by_id = {rule["id"]: rule for rule in export["rules"]}
    extra = {(i.removeprefix("integration."), d): x for i, rule in by_id.items() for d in "RC"
             if (x := extra_text(rule, by_id, d))}
    for rule in export["rules"]:
        parsed = parse_legacy(rule.get("legacy_id"))
        node = by_key[parsed[2]].get(parsed[:2]) if parsed else None
        if node is None:
            unknown.append(f"{rule['id']} ({rule.get('legacy_id')})")
            continue
        st = {DOMAINS[v["domain"]]: v for v in rule["verification"]}
        cls = exponent_class(rule)
        status = {}
        for d in "RC":
            status[d] = record_status(st[d])
            if status[d] == "x" and ((rule["id"], st[d]["domain"]) in no_instance | no_common.keys() or (d == "R" and any(
                    uses_symbol(rule.get(k), "nums1", "i") for k in ("pattern", "replacement", "conditions")))):
                status[d] = "na"
            if d == "C" and status[d] == "r" and (rule["id"], "v1") in special:
                status[d] = "b"
            if status[d] in INTEGER_ONLY:
                exponent_classes[d][cls] += 1
                if cls == "free":
                    status[d] = INTEGER_ONLY[status[d]]
        status["R"] = on_part_of_domain(rule, status["R"])
        check_examined(rule, status)
        recs_of[node].append({
            "id": rule["id"].removeprefix("integration."),
            "R": status["R"],
            "C": status["C"],
            "tR": st["R"].get("theorem", ""),
            "tC": st["C"].get("theorem", ""),
            "f": first_finding(rule),
        })
        if why := {d: x for d in "RC" if (x := no_common.get((rule["id"], st[d]["domain"])))}:
            recs_of[node][-1]["nc"] = why
        if where := excluded_points(rule):
            recs_of[node][-1]["w"] = where
        if rule["id"] in ranges:
            recs_of[node][-1]["g"] = ranges[rule["id"]]
        if cut := branch_cuts(rule, status):
            recs_of[node][-1]["w"] = ", and ".join(filter(None, [recs_of[node][-1].get("w"), cut]))
    # Extension records: proofs of v1 catalogue rules under the non-integer
    # power extension, which covers every exponent.
    ext_names = []
    for data in extensions or []:
        name = extension_name(data)
        ext_names.append(name)
        for rule in data["records"]:
            parsed = parse_legacy(rule.get("legacy_id"))
            node = by_key[parsed[2]].get(parsed[:2]) if parsed else None
            if node is None:
                unknown.append(f"{name}: {rule['id']} ({rule.get('legacy_id')})")
                continue
            rec = {"id": rule["id"].removeprefix("integration."), "ext": name}
            for v in rule["verification"]:
                d = DOMAINS[v["domain"]]
                st = record_status(v)
                if d == "C" and st == "r" and (rule["id"], name) in special:
                    st = "b"
                rec[d] = st
                rec["t" + d] = v.get("theorem", "")
            stated = by_id.get(rule["id"], rule)
            if "R" in rec:
                rec["R"] = on_part_of_domain(stated, rec["R"])
            check_examined(stated, rec)
            recs_of[node].append(rec)
    why_of = {}
    for x in report["not_migrated"]:
        parsed = parse_legacy(x["legacy_id"])
        node = by_key[parsed[2]].get(parsed[:2]) if parsed else None
        if node is None:
            unknown.append(f"not migrated: {x['legacy_id']}")
            continue
        if not why_of.get(node, "").startswith("unsupported"):
            why_of[node] = " ".join(x["reason"].split())
    if unknown:
        sys.exit("legacy ids not in data/rubi-rules.tsv or data/rubi-release-rules.tsv:\n  "
                 + "\n  ".join(unknown[:20]))

    # One row per distinct rule of either list. Its home is its release
    # locator where the release has it, else its 4.16.1 locator, else its
    # list locator.
    members = collections.defaultdict(list)
    for i in range(len(locs)):
        members[find(i)].append(i)
    kind_rank = {"r": 0, "o": 1, "l": 2}

    def loc_key(i):
        kind, path, n = locs[i]
        return kind_rank[kind], chapter_of(path)[0], section_key(path), n

    rows = []
    merge = collections.Counter()
    for group in members.values():
        listed = [i for i in group if locs[i][0] != "r"]
        group = sorted(group, key=loc_key)
        row = {"locs": [locs[i] for i in group], "recs": [r for i in group for r in recs_of.get(i, [])]}
        whys = [why_of[i] for i in group if i in why_of]
        row["recs"].sort(key=lambda r: (r["id"], r.get("ext", "")))
        for r in row["recs"]:
            if r["id"] in excluded:
                r["xc"] = excluded[r["id"]]
        # A variant for a special case does not settle the rule.
        counted = [r for r in row["recs"] if "xc" not in r]
        if counted:
            for d in "RC":
                row[d] = max((r[d] for r in counted if d in r), key=RANK.__getitem__)
                if any(r.get("ext") and r.get(d) in ("p", "pv", "pd") for r in counted):
                    row["x" + d] = 1
                if any(r.get("ext") and r.get(d) == "r" for r in counted):
                    row["xr" + d] = 1
                    if row[d] in ("u", "b"):
                        row[d] = "r"
                elif any(r.get("ext") and r.get(d) == "b" for r in counted) and row[d] == "u":
                    row[d] = "b"
                if row[d] in ("p", "pv") and variant_only(counted, extra, d):
                    row[d] = "pd"
            row["g"] = {d: found for d in "RC" if row[d] in ("p", "pv") and (
                found := min((r["g"][d] for r in counted if d in r.get("g", {})), default=""))}
            # Every proof asks for more than RUBI's rule does: it is of a variant with a further condition,
            # or the statement itself has a condition that does not follow from RUBI's tests.
            row["e"] = {}
            for d in "RC":
                if row[d] in ("p", "pv", "pd") and (conditions := only_with(counted, extra, d)):
                    row["e"][d] = conditions
        elif whys:
            # A rule listed as unsupported (it uses a symbol or construct OSR has
            # no semantics for) is "unsupported"; the others need non-integer powers.
            unsup = [w for w in whys if w.startswith("unsupported")]
            # One whose reason starts "not applicable" is a procedure with nothing to prove.
            na = [w for w in whys if w.startswith("not applicable")]
            row["R"] = row["C"] = "x" if unsup else "na" if na else "nm"
            row["why"] = (unsup or na or whys)[0]
        else:
            row["R"] = row["C"] = "ns"
        rows.append(row)
        merge["home_" + locs[group[0]][0]] += 1
        if not listed:
            merge["release_only"] += 1
        merge["release_stated"] += sum(1 for i in group if locs[i][0] == "r" and i in recs_of)
    # Sections: every path a locator names, in chapter and numeric order.
    release_paths = {path for path, *_ in release_rules}
    paths = sorted({loc[1] for row in rows for loc in row["locs"]},
                   key=lambda p: (chapter_of(p)[0], section_key(p)))
    sec_index = {p: i for i, p in enumerate(paths)}
    rows.sort(key=lambda r: (sec_index[r["locs"][0][1]], kind_rank[r["locs"][0][0]], r["locs"][0][2]))
    chapters: dict[int, dict] = {}
    sections = []
    for p in paths:
        cnum, ctitle = chapter_of(p)
        num, title = split_section(p)
        sec = {"path": p, "num": num, "title": title, "ch": cnum}
        if p not in release_paths:
            sec["old"] = 1
        sections.append(sec)
        chapters.setdefault(cnum, {"num": cnum, "title": ctitle})

    def counts(items):
        c = {"total": 0, "R": collections.Counter(), "C": collections.Counter()}
        for r in items:
            c["total"] += 1
            for d in "RC":
                c[d][r[d]] += 1
        return {"total": c["total"], "R": {k: c["R"][k] for k in ORDER if c["R"][k]},
                "C": {k: c["C"][k] for k in ORDER if c["C"][k]}}

    main_rows = rows
    for s in sections:
        s["rubi"] = counts(r for r in main_rows if r["locs"][0][1] == s["path"])
    for c in chapters.values():
        c["rubi"] = counts(r for r in main_rows if chapter_of(r["locs"][0][1])[0] == c["num"])
        c["issue"] = issue_map.get(str(c["num"])) or (
            f"{REPO_URL}/issues?q=is%3Aissue+label%3Atracking+in%3Atitle+%22Chapter+{c['num']}%3A%22")

    build_info = export.get("build", {})
    meta = {
        "commit": commit,
        "lean_toolchain": build_info.get("lean_toolchain", ""),
        "mathlib_revision": build_info.get("mathlib_revision", ""),
        "source_digest": build_info.get("source_digest", ""),
        "records": len(export["rules"]),
        "not_migrated_listed": len(report["not_migrated"]),
        "list_rules": len(rules),
        "release_rules": len(release_rules),
        "rubi_rules": len(main_rows),
        "home_release": merge["home_r"],
        "home_416": merge["home_o"],
        "home_list": merge["home_l"],
        "release_only": merge["release_only"],
        "release_stated": merge["release_stated"],
        "labels": LABELS,
        "exponent_classes": {d: {k: exponent_classes[d][k] for k in ("literal", "forced", "free")} for d in "RC"},
        "extensions": ext_names,
        "extension_records": sum(len(d["records"]) for d in extensions or []),
        "extension_refuted": {d: sum(1 for r in main_rows if r.get("xr" + d)) for d in "RC"},
        "ranges": {d: {k: sum(1 for r in main_rows if r[d] in ("p", "pv") and r.get("g", {}).get(d, "") == k)
                       for k in ("exact", "sufficient", "")} for d in "RC"},
        "extra": {d: sum(1 for r in main_rows if r[d] in ("p", "pv") and d in r.get("e", {})) for d in "RC"},
        "kinds": KINDS,
        "order": ORDER,
        "rubi": counts(main_rows),
        "repo": REPO_URL,
        "contributing": CONTRIBUTING_URL,
        "tracking": REPO_URL + "/issues?q=label%3Atracking",
    }
    return {"meta": meta, "chapters": [chapters[k] for k in sorted(chapters)],
            "sections": sections, "rows": [compact(r, sec_index) for r in rows]}


def compact(row: dict, sec_index: dict) -> dict:
    kind, path, n = row["locs"][0]
    out = {"s": sec_index[path], "n": n, "R": row["R"], "C": row["C"]}
    if kind != "r":
        out["k"] = kind
    if len(row["locs"]) > 1:
        out["a"] = [[k, sec_index[p], m] for k, p, m in row["locs"][1:]]
    if row.get("why"):
        out["why"] = row["why"]
    if row["recs"]:
        out["recs"] = row["recs"]
    if row.get("g"):
        out["g"] = row["g"]
    if row.get("e"):
        out["e"] = row["e"]
    x = "".join(d for d in "RC" if row.get("x" + d))
    if x:
        out["x"] = x
    xr = "".join(d for d in "RC" if row.get("xr" + d))
    if xr:
        out["xr"] = xr
    return out


# ---------------------------------------------------------------- STATUS.md

def proved(c: dict) -> int:
    """Proved for every exponent (with or without a provisional mapping)."""
    return c.get("p", 0) + c.get("pv", 0)


def integer_only(c: dict) -> int:
    return c.get("i", 0) + c.get("iv", 0)


def provisional(c: dict) -> int:
    return c.get("pv", 0) + c.get("iv", 0)


def toolchain(m: dict) -> str:
    return "Lean " + m["lean_toolchain"].split(":")[-1] + ", Mathlib `" + m["mathlib_revision"][:7] + "`"


def snapshot(m: dict) -> str:
    at = f" at commit `{m['commit']}`" if m["commit"] else ""
    return f"the export of the main line{at} ({toolchain(m)})"


def exponent_note(m: dict) -> str:
    """What "proved" and "integer exponents only" mean, with the record split."""
    x = m["exponent_classes"]["R"]
    ext = (f" or under the non-integer power extension (`fractional_powers/1`, "
           f"{fmt(m['extension_records'])} records)" if m["extensions"] else "")
    return ("OSR v1 reads a power only at integer exponents, so a v1 proof of a rule with a symbolic "
            "exponent, such as (a+b x)^m, says nothing about m = 1/2. A rule counts as proved only if a "
            "proof covers every exponent: a v1 proof whose exponents are all integers (constants, or "
            f"variables the rule's conditions force to be integers){ext}. Over ℝ that means every real "
            "exponent: a non-integer power needs a positive base (a negative base with a non-integer "
            "exponent is undefined in the reals, so such instances are excluded, not unproved). Over ℂ it "
            "means every complex exponent, with the principal power: bases on the branch cut (the "
            "non-positive reals) are excluded except for integer exponents. Other v1 proofs count as proved for integer exponents only. Of the "
            f"{fmt(sum(x.values()))} v1 records proved over ℝ, {fmt(x['literal'])} have only constant "
            f"integer exponents, {fmt(x['forced'])} have symbolic exponents that their conditions force to "
            f"be integers, and {fmt(x['free'])} have exponents that may be non-integers."
            + refuted_note(m) + special_note(m))


def refuted_note(m: dict) -> str:
    """Rows with a counterexample under the extension; empty if there are none."""
    r = m.get("extension_refuted", {})
    if not any(r.values()):
        return ""
    return (f" Under the extension, {fmt(r.get('R', 0))} rules are refuted over ℝ and "
            f"{fmt(r.get('C', 0))} over ℂ: a counterexample at a non-integer exponent. Such a rule "
            "counts as refuted unless another of its records is proved (a v1 proof for integer exponents, "
            "or a proved variant), whose status it keeps.")


def special_note(m: dict) -> str:
    """What "refuted, but may hold at ordinary points" means; empty if no rule has it."""
    if not m["rubi"]["C"].get("b"):
        return ""
    return (" Over ℂ, a rule counts as refuted but possibly right at ordinary points if its counterexample "
            "lies on a branch cut or at an isolated point and numerical tests found no other clear failure "
            "(`data/complex-special-points.tsv`): log x fails as an antiderivative of 1/x at x = -1, where the "
            "complex logarithm jumps.")


def unstated(m: dict) -> list[str]:
    """The statuses of rules with no statement that occur anywhere ("nm", "ns"), as table columns."""
    return [k for k in ("nm", "ns") if m["rubi"]["R"].get(k)]


def range_note(m: dict) -> str:
    """For how many proved rules the exact range of the parameters is known."""
    R, C = m["ranges"]["R"], m["ranges"]["C"]
    return ("A proof shows that a rule's conditions are sufficient, not that they are necessary. "
            f"For {fmt(R['exact'])} of the proved rules over ℝ and {fmt(C['exact'])} over ℂ, tests with sampled "
            "values, not proofs, show that the conditions are exact: the formula fails for all other parameters, "
            "or there is no condition and it holds wherever both sides have a value. "
            f"They are only known to be sufficient for {fmt(R['sufficient'])} over ℝ and {fmt(C['sufficient'])} "
            f"over ℂ. The other {fmt(R[''])} and {fmt(C[''])} have not been examined "
            "(`data/condition-ranges.tsv`).")


def extra_note(m: dict) -> str:
    """How many of the proved rules are proved only with a further condition."""
    e, R, C = m["extra"], m["rubi"]["R"], m["rubi"]["C"]
    return (f"Of the {fmt(proved(R))} rules proved over ℝ, {fmt(e['R'])} are proved only with an extra condition, and "
            f"of the {fmt(proved(C))} over ℂ, {fmt(e['C'])}: the proof is of a variant that asks for something the "
            "statement of the rule does not, such as a denominator that is not 0, or the statement itself has "
            "such a condition, which RUBI's tests do not imply. The status page shows the "
            "condition next to each of these rules.")


def table_columns(m: dict) -> list[tuple[str, str, Callable[[dict], int]]]:
    """(domain, heading, count) for each column; a status that no rule has gets no column."""
    def plain(key: str) -> Callable[[dict], int]:
        return lambda c: c.get(key, 0)

    labels = {k: m["labels"][k][0].upper() + m["labels"][k][1:] for k in unstated(m)}
    columns = [("R", "ℝ proved", proved), ("R", "ℝ integer exponents only", integer_only),
               ("R", "ℝ proved on part of the domain", plain("pd")), ("R", "ℝ refuted", plain("r")),
               ("R", "ℝ unproved", plain("u")), ("R", "ℝ unsupported", plain("x")),
               ("R", "ℝ not applicable", plain("na")), *(("R", v, plain(k)) for k, v in labels.items()),
               ("C", "ℂ proved", proved), ("C", "ℂ integer exponents only", integer_only),
               ("C", "ℂ refuted", plain("r")), ("C", "ℂ refuted, may hold at ordinary points", plain("b")),
               ("C", "ℂ unproved", plain("u")), ("C", "ℂ unsupported", plain("x")),
               ("C", "ℂ not applicable", plain("na"))]
    return [c for c in columns if c[2](m["rubi"][c[0]])]


def table_head(m: dict, first: str) -> list[str]:
    columns = table_columns(m)
    return ["| " + " | ".join([first, "Rules", *(name for _, name, _ in columns)]) + " |",
            "|---|" + "--:|" * (1 + len(columns))]


def table_row(m: dict, name: str, k: dict) -> str:
    counts = [fmt(count(k[domain])) for domain, _, count in table_columns(m)]
    return "| " + " | ".join([name, fmt(k["total"]), *counts]) + " |"


def sec_name(s: dict) -> str:
    return f"{s['num']} {s['title']}" + (" (Rubi 4.16.1 numbering)" if s.get("old") else "")


def placement(m: dict) -> str:
    return (f"The scope is every rule of the Rubi 4.17.3.0 release (`data/rubi-release-rules.tsv`, "
            f"{fmt(m['release_rules'])} rules) and of the rule list (`data/rubi-rules.tsv`, "
            f"{fmt(m['list_rules'])} rules, from Rubi 4.16.1 and a later maintenance revision). Rules with "
            "the same pattern, conditions, and result, up to the names of pattern variables, are the same "
            f"rule and are counted once: {fmt(m['home_release'])} at their section and number in the release, "
            f"{fmt(m['home_416'])} that the release lacks at their Rubi 4.16.1 place, and {fmt(m['home_list'])} "
            f"at their place in the list. {fmt(m['release_only'])} rules are in the release only.")


def status_md(data: dict) -> str:
    m = data["meta"]
    t = m["rubi"]
    lines = [
        "# Status of Rubi's integration rules",
        "",
        "<!-- Generated by scripts/status_inventory.py; do not edit. -->",
        "",
        f"Status of Rubi's {fmt(m['rubi_rules'])} distinct integration rules, per domain, "
        f"from {snapshot(m)}, which has {fmt(m['records'])} rule records. {placement(m)} "
        "A rule counts as proved if it, or a strengthened or corrected variant of it, has a Lean proof. "
        "A variant that covers only a special case, such as one with two parameters equal, does not count. "
        "Proofs on working branches appear here after the next export. "
        f"The status page is <{SITE_URL}>; [CONTRIBUTING.md](CONTRIBUTING.md) explains how to help.",
        "",
        "| Status | ℝ | ℂ |",
        "|---|--:|--:|",
    ]
    for k in ORDER:
        r, c = t["R"].get(k, 0), t["C"].get(k, 0)
        if r or c:
            lines.append(f"| {m['labels'][k]} | {fmt(r)} | {fmt(c)} |")
    lines.append(f"| **total** | {fmt(t['total'])} | {fmt(t['total'])} |")
    lines += ["", extra_note(m), "", exponent_note(m), "", range_note(m)]
    lines += [
        "",
        "## By chapter",
        "",
        *table_head(m, "Chapter"),
    ]
    for c in data["chapters"]:
        if c["rubi"]["total"]:
            lines.append(table_row(m, f"{c['num']} {c['title']}", c["rubi"]))
    lines += [
        "",
        "## By section",
        "",
        "Proved means proved for every exponent. The counts include proofs whose symbol mapping is "
        "provisional: the proof is complete, but the meaning OSR gives to a symbol is not settled. In the other "
        "proofs each symbol has its standard meaning, checked by this project against a source that the export "
        "names, or a convention of OSR that the export states, such as a > b over ℂ between real values only. "
        "Conditions can be narrower than necessary. Unsupported rules use a function or a Rubi construct OSR has no semantics for "
        "(the status page names it). Rules that are not applicable use the imaginary unit, which has no real "
        "value, or have no instance in that domain (`data/no-instance.tsv`), or no point where both sides have a "
        "value there (`data/no-common-domain.tsv`). "
        "Sections follow the Rubi 4.17.3.0 release. A section marked Rubi 4.16.1 numbering holds rules "
        "that the release lacks, under their 4.16.1 section.",
    ]
    for c in data["chapters"]:
        secs = [s for s in data["sections"] if s["ch"] == c["num"] and s["rubi"]["total"]]
        if not secs:
            continue
        lines += [
            "",
            f"### {c['num']} {c['title']}",
            "",
            *table_head(m, "Section"),
        ]
        for s in secs:
            lines.append(table_row(m, sec_name(s).replace("|", "\\|"), s["rubi"]))
    lines.append("")
    return "\n".join(lines)


# ------------------------------------------------------------- README.md

README_BEGIN = "<!-- status:begin (generated by scripts/status_inventory.py) -->"
README_END = "<!-- status:end -->"


def readme_status(data: dict) -> str:
    m = data["meta"]
    R, C = m["rubi"]["R"], m["rubi"]["C"]
    rows = [
        README_BEGIN,
        f"Of Rubi's {fmt(m['rubi_rules'])} integration rules, from {snapshot(m)}:",
        "",
        "| | ℝ | ℂ |",
        "|---|--:|--:|",
        f"| Proved for every exponent | {fmt(proved(R))} ({fmt(R.get('pv', 0))} with a provisional mapping) | {fmt(proved(C))} ({fmt(C.get('pv', 0))} with a provisional mapping) |",
        f"| ... of these, only with an extra condition | {fmt(m['extra']['R'])} | {fmt(m['extra']['C'])} |",
        *([f"| Proved for integer exponents only | {fmt(integer_only(R))} | {fmt(integer_only(C))} ({fmt(C.get('iv', 0))} with a provisional mapping) |"]
          if integer_only(R) or integer_only(C) else []),
        *([f"| Proved on part of the domain | {fmt(R.get('pd', 0))} | {fmt(C.get('pd', 0))} |"]
          if R.get("pd") or C.get("pd") else []),
        *([f"| Refuted as transcribed | {fmt(R.get('r', 0))} | {fmt(C.get('r', 0))} |"]
          if R.get("r") or C.get("r") else []),
        *([f"| Refuted, but may hold at ordinary points | {fmt(R.get('b', 0))} | {fmt(C.get('b', 0))} |"]
          if R.get("b") or C.get("b") else []),
        f"| Unproved | {fmt(R.get('u', 0))} | {fmt(C.get('u', 0))} |",
        f"| Unsupported (a symbol OSR has no semantics for) | {fmt(R.get('x', 0))} | {fmt(C.get('x', 0))} |",
        f"| Not applicable (uses the imaginary unit, has no instance, or has no point where both sides have a value) | {fmt(R.get('na', 0))} | {fmt(C.get('na', 0))} |",
        *([f"| Non-integer powers, not yet stated | {fmt(R.get('nm', 0))} | {fmt(C.get('nm', 0))} |"]
          if R.get("nm") or C.get("nm") else []),
        *([f"| Not started | {fmt(R.get('ns', 0))} | {fmt(C.get('ns', 0))} |"]
          if R.get("ns") or C.get("ns") else []),
        "",
        "A rule counts as proved if it, or a strengthened or corrected variant of it, is proved. "
        "A variant that covers only a special case, such as one with two parameters equal, does not count. "
        "A proof in OSR v1 covers integer exponents only; a rule with a symbolic exponent is proved for "
        "every exponent once its conditions force the exponents to be integers or it is also proved under "
        "the non-integer power extension. "
        "The rules are those of the Rubi 4.17.3.0 release and of a later rule list, each counted once, "
        "at its place in the release where the release has it. "
        f"[STATUS.md](STATUS.md) has the counts per chapter and section, and the "
        f"[status page]({SITE_URL}) lists every rule with its Lean theorems.",
        README_END,
    ]
    return "\n".join(rows)


def update_readme(path: pathlib.Path, data: dict) -> None:
    if not path.exists():
        return
    text = path.read_text(encoding="utf-8")
    i, j = text.find(README_BEGIN), text.find(README_END)
    if i < 0 or j < i:
        return
    path.write_text(text[:i] + readme_status(data) + text[j + len(README_END):], encoding="utf-8")


# ------------------------------------------------------------ issue bodies

def issue_title(c: dict) -> str:
    return f"Chapter {c['num']}: {c['title']} ({fmt(c['rubi']['total'])} rules)"


def section_line(s: dict) -> str:
    k = s["rubi"]
    r, c = k["R"], k["C"]
    real = [f"proved {fmt(proved(r))}"]
    if integer_only(r):
        real.append(f"integer exponents only {fmt(integer_only(r))}")
    if r.get("r"):
        real.append(f"refuted {fmt(r['r'])}")
    if r.get("nm"):
        real.append(f"non-integer powers not yet stated {fmt(r['nm'])}")
    if r.get("u"):
        real.append(f"unproved {fmt(r['u'])}")
    if r.get("x"):
        real.append(f"unsupported {fmt(r['x'])}")
    if r.get("na"):
        real.append(f"not applicable {fmt(r['na'])}")
    if r.get("ns"):
        real.append(f"not started {fmt(r['ns'])}")
    cx = [f"proved {fmt(proved(c))}"]
    if integer_only(c):
        cx.append(f"integer exponents only {fmt(integer_only(c))}")
    if provisional(c):
        cx.append(f"{fmt(provisional(c))} of these provisional")
    if c.get("r"):
        cx.append(f"refuted {fmt(c['r'])}")
    cx.append(f"unproved {fmt(c.get('u', 0))}")
    if c.get("b"):
        cx.append(f"refuted but may hold at ordinary points {fmt(c['b'])}")
    if c.get("x"):
        cx.append(f"unsupported {fmt(c['x'])}")
    if c.get("na"):
        cx.append(f"not applicable {fmt(c['na'])}")
    n = k["total"]
    title = s["title"] + ("; Rubi 4.16.1 numbering" if s.get("old") else "")
    return (f"- {s['num']} ({title}): {fmt(n)} rule{'s' if n != 1 else ''} — "
            f"ℝ {', '.join(real)}; ℂ {', '.join(cx)}")


def real_open(r: dict) -> str:
    """The open real statuses of a chapter, as the end of a sentence."""
    parts = [f"{fmt(r.get('u', 0))} are unproved", f"{fmt(r.get('x', 0))} are unsupported"]
    if r.get("nm"):
        parts.append(f"{fmt(r['nm'])} need non-integer powers and are not yet stated")
    if r.get("ns"):
        parts.append(f"{fmt(r['ns'])} are not started")
    return ", ".join(parts[:-1]) + ", and " + parts[-1]


def stated_note(m: dict) -> str:
    if unstated(m):
        return ("Statements for not-started rules are being generated from Rubi's rule data, so please "
                "don't write them by hand. ")
    return ("Every rule OSR can express is stated, most of them mechanically from Rubi's rule data, so "
            "please don't state a rule by hand: an unsupported rule needs a registry change first. ")


def issue_body(data: dict, c: dict) -> str:
    m = data["meta"]
    secs = [s for s in data["sections"] if s["ch"] == c["num"] and s["rubi"]["total"]]
    k = c["rubi"]
    lines = [
        "🤖 Generated from the status inventory; maintained by the fork's maintainer.",
        "",
        f"This issue tracks chapter {c['num']} of Rubi, {c['title'].lower()}: {fmt(k['total'])} rules in "
        f"{len(secs)} sections. Over ℝ, {fmt(proved(k['R']))} are proved for every real exponent and "
        f"{fmt(integer_only(k['R']))} for integer exponents only, {fmt(k['R'].get('r', 0))} are "
        f"refuted as transcribed, {real_open(k['R'])}. Over ℂ, {fmt(proved(k['C']))} are proved for every "
        f"complex exponent and {fmt(integer_only(k['C']))} for integer exponents only, "
        f"{fmt(k['C'].get('r', 0))} are refuted, and {fmt(k['C'].get('u', 0) + k['C'].get('x', 0))} are open.",
        "",
        f"**To take part**, pick a unit (one file of about 25 rules) on the [work board]({SITE_URL}work/) and "
        f"open a [claim issue]({CLAIM_URL}) that names it. Open a draft pull request within 3 days; a claim "
        "lapses after 14 days without activity. Hold one unit until your first pull request is merged, and up "
        "to three after that. "
        f"See [CONTRIBUTING.md]({m['contributing']}) for what to do and the bar a pull request must meet, "
        f"and the [status page]({SITE_URL}) for every rule's status and Lean theorems.",
        "",
        "The most valuable open work is on rules proved for integer exponents only: a v1 proof says "
        "nothing about non-integer exponents such as m = 1/2. Prove them for every exponent under the "
        f"non-integer power extension, as CONTRIBUTING.md describes. {stated_note(m)}"
        "Sections follow the Rubi 4.17.3.0 release, and each rule is listed once. A section marked "
        "Rubi 4.16.1 numbering holds rules that the release lacks; the status page shows every rule's "
        "other locators.",
        "",
        "## Sections",
        "",
    ]
    lines += [section_line(s) for s in secs]
    lines += [
        "",
        f"Counts from {snapshot(m)}. Proofs on working branches appear after the next export, "
        "when this issue is regenerated.",
        "",
    ]
    return "\n".join(lines)


# -------------------------------------------------------------------- main

def main(argv=None) -> int:
    gc.disable()  # one short run over 150 MB of JSON: collecting costs seconds and frees nothing
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("export", type=pathlib.Path, help="export directory written by `just export`")
    ap.add_argument("--rules", type=pathlib.Path, default=ROOT / "data" / "rubi-rules.tsv",
                    help="vendored Rubi rule list (default: data/rubi-rules.tsv)")
    ap.add_argument("--release-rules", type=pathlib.Path, default=ROOT / "data" / "rubi-release-rules.tsv",
                    help="vendored rule list of the release (default: data/rubi-release-rules.tsv)")
    ap.add_argument("--commit", default="", help="commit of this repository the export was made from")
    ap.add_argument("--issue-map", type=pathlib.Path, default=ROOT / "data" / "tracking-issues.json",
                    help='JSON object from chapter number to tracking-issue URL, e.g. {"4": "https://…/issues/12"} '
                         "(default: data/tracking-issues.json, if present)")
    ap.add_argument("--out", type=pathlib.Path, default=ROOT, help="repository root to write into")
    ap.add_argument("--issues", type=pathlib.Path, help="also write chapter tracking-issue bodies here")
    a = ap.parse_args(argv)

    export = json.loads((a.export / "integration.osr.json").read_text(encoding="utf-8"))
    report = json.loads((a.export / "integration.report.json").read_text(encoding="utf-8"))
    issue_map = json.loads(a.issue_map.read_text(encoding="utf-8")) if a.issue_map and a.issue_map.exists() else {}
    rules = load_rules(a.rules)
    if not rules:
        sys.exit(f"no Rubi rules found in {a.rules}")
    data = build(export, report, rules, load_rules(a.release_rules), issue_map, a.commit,
                 load_extensions(a.export))

    site = a.out / "site"
    site.mkdir(parents=True, exist_ok=True)
    (site / "data.json").write_text(
        json.dumps(data, ensure_ascii=False, separators=(",", ":"), sort_keys=True) + "\n", encoding="utf-8")
    (a.out / "STATUS.md").write_text(status_md(data), encoding="utf-8")
    update_readme(a.out / "README.md", data)
    if a.issues:
        a.issues.mkdir(parents=True, exist_ok=True)
        titles = ["# Tracking issues", "", "Create each issue with the label `tracking`, this title, and the body file.", ""]
        for c in data["chapters"]:
            if not c["rubi"]["total"]:
                continue
            name = f"chapter-{c['num']}.md"
            (a.issues / name).write_text(issue_body(data, c), encoding="utf-8")
            titles.append(f"- `{name}`: {issue_title(c)}")
        (a.issues / "TITLES.md").write_text("\n".join(titles) + "\n", encoding="utf-8")

    t = data["meta"]["rubi"]
    m = data["meta"]
    print(f"{fmt(m['list_rules'])} list rules and {fmt(m['release_rules'])} release rules -> "
          f"{fmt(m['rubi_rules'])} distinct rules "
          f"(home: {fmt(m['home_release'])} release, {fmt(m['home_416'])} 4.16.1, {fmt(m['home_list'])} list; "
          f"{fmt(m['release_only'])} release only); {fmt(m['release_stated'])} release entries stated")
    for d in "RC":
        print(f"  {SYMBOL[d]}: " + ", ".join(f"{m['labels'].get(k, 'with an extension proof')} {fmt(v)}"
                                           for k, v in t[d].items()))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
