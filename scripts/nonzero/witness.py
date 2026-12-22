"""Read the witness of a counterexample: the values its Lean proof gives to the metavariables.

The values stand in the theorem, in a lemma it uses, or in its docstring.  A reading counts only
if the conditions of the rule hold there; otherwise the witness is unknown (None).
"""
from __future__ import annotations

import functools
import math
import re

VALUE = r"(\(\([^)]*\)[^)]*\)|\([^()]*\)|[-−]?[\w./√^*]+)"
END = r"(?=\n\n(?:/--|theorem|lemma|def|end|section|private|noncomputable|open|@)|\Z)"
REST_ZERO = (r"every (?:other )?(?:metavariable|parameter)\w* (?:is |= ?)?0|env = \(fun s => 0\)|"
             r"all (?:metavariables|parameters) 0|other (?:metavariables|parameters)(?: are)?"
             r"(?: set to)? 0|remaining \w+ 0|others? (?:are )?0")


def number(v: str | None) -> complex | None:
    if v is None:
        return None
    v = v.replace("−", "-").replace("Real.pi", "pi").replace("π", "pi").replace("√", "sqrt")
    v = re.sub(r":\s*[ℝℂK𝕜]", "", v.replace("^", "**")).strip()
    v = re.sub(r"\b[Ii]\b", "1j", v)
    if not re.fullmatch(r"[-+*/().\d\sjpisqrt]+", v):
        return None
    try:
        return complex(eval(v, {"__builtins__": {}, "pi": math.pi, "sqrt": math.sqrt}))
    except Exception:  # noqa: BLE001 - any unreadable value is unknown
        return None


class Unknown(Exception):
    pass


def term(t: dict, env):
    k = t["kind"]
    if k == "OMI":
        return complex(int(t["integer"]))
    if k == "OMV":
        v = env(t["name"])
        if v is None:
            raise Unknown
        return v
    if k == "OMA" and "name" in t["applicant"]:
        f, a = t["applicant"]["name"], [term(z, env) for z in t["arguments"]]
        try:
            if f == "plus":
                return sum(a)
            if f == "times":
                return functools.reduce(lambda p, q: p * q, a)
            if f == "power":
                return a[0] ** a[1]
            if f == "root":
                return a[0] ** (1 / a[1])
        except (ZeroDivisionError, OverflowError):
            pass
    raise Unknown


def holds(t: dict, env) -> bool | None:
    """Whether a condition holds, or None."""
    f, a = t["applicant"]["name"], t["arguments"]
    if f in ("or", "and"):
        r = [holds(z, env) for z in a]
        decisive = f == "or"
        return decisive if decisive in r else None if None in r else not decisive
    try:
        if f in ("in", "notin"):
            if a[1].get("name") != "Z":
                return None
            v = term(a[0], env)
            return (abs(v - round(v.real)) < 1e-9) == (f == "in")
        p, q = [term(z, env) for z in a]
    except (Unknown, KeyError):
        return None
    near = abs(p - q) < 1e-9
    return {"eq": near, "neq": not near, "gt": p.real > q.real + 1e-9,
            "geq": p.real > q.real - 1e-9}.get(f)


def from_docstring(d: str):
    env, rest = {}, "0" if re.search(REST_ZERO, d) else None
    for m in re.finditer(r"((?:\b[A-Za-z]\w* ?= ?)+)" + VALUE, d):
        for n in re.findall(r"([A-Za-z]\w*) ?=", m[1]):
            if n not in ("env", "x", "I1", "I2"):
                env.setdefault(n, m[2])
    if re.search(r"1`? for (?:every|all|the) other", d):
        rest = "1"
    return (env, rest) if rest or env else None


def from_lean(t: str):
    for m in re.finditer(r"fun \(?(\w+)(?: ?: ?String)?\)? ?=>\s*(.*?)(?=\n  \S|\n\n|:= by|;|\Z)", t, re.S):
        s, b = m[1], m[2]
        if "if " + s not in b:
            continue
        env: dict[str, str] = {}
        for k in re.finditer(r"if (.*?) then\s*(.*?)\s*else", b, re.S):
            for n in re.findall(r'"(\w+)"', k[1]):
                env.setdefault(n, k[2].strip().strip("()").split(":")[0].strip())
        rest = re.match(r"\(?\s*([-\w./]+)", b.rsplit("else", 1)[1].strip())
        return env, rest[1] if rest else None
    cases = re.findall(r'\| ("[^=]*?) => \(?([-\w./]+)', t)
    if cases:
        env = {}
        for a, v in cases:
            for n in re.findall(r'"(\w+)"', a):
                env.setdefault(n, v)
        rest = re.search(r"\| _ => \(?([-\w./]+)", t)
        return env, rest[1] if rest else None
    m = re.search(r"fun (?:_|s|n)(?: ?: ?String)? ?=> \(?([-\d./]+)", t)
    if m:
        env = {}
        for u in re.finditer(r'(?:Function\.)?update .*?"(\w+)" \(?([-\w./]+)', t):
            if u[1] != "x":
                env.setdefault(u[1], u[2])
        return env, m[1]
    return None


def from_ones(t: str):
    m = re.search(r"Toolkit\.ones \[([^\]]*)\]", t)
    return ({n: "1" for n in re.findall(r'"(\w+)"', m[1])}, "0") if m else None


class Witnesses:
    def __init__(self, root):
        self.root, self.texts, self.lemmas = root, {}, None

    def text(self, module: str) -> str:
        if module not in self.texts:
            p = self.root / (module.replace(".", "/") + ".lean")
            self.texts[module] = p.read_text(encoding="utf-8") if p.exists() else ""
        return self.texts[module]

    def lemma(self, name: str, module: str) -> str:
        """The text of a declaration, by the last part of its name, from its module first."""
        n = name.split(".")[-1]
        m = re.search(r"(?:theorem|lemma|def|abbrev) (?:\w+\.)*" + re.escape(n)
                      + r"\b.*?(?=\n\n|\Z)", self.text(module), re.S)
        if m:
            return m[0]
        if self.lemmas is None:
            self.lemmas = {}
            for p in (self.root / "OSR").rglob("*.lean"):
                for m in re.finditer(r"^(?:@\[[^\]]*\] )?(?:private |noncomputable )*(?:theorem|lemma|def|abbrev) "
                                     r"([\w.']+).*?" + END, p.read_text(encoding="utf-8"), re.S | re.M):
                    self.lemmas.setdefault(m[1].split(".")[-1], m[0])
        return self.lemmas.get(n, "")

    def read(self, theorem: str, module: str, rule: dict):
        """((values, the value of the other metavariables), where it stands), or (None, why)."""
        def valid(e) -> bool:
            if not e or (e[1] is not None and number(e[1]) is None):
                return False
            return all(holds(c, lambda n: number(e[0].get(n, e[1]))) is not False
                       for c in rule["conditions"])
        n = theorem.split(".")[-1]
        m = re.search(r"(?:/--((?:(?!-/).)*)-/\s*)?(?:omit [^\n]*\n)?(?:@\[[^\n]*\n)?(?:theorem|lemma) "
                      r"(?:\w+\.)*" + re.escape(n) + r"\b(.*?)" + END, self.text(module), re.S)
        if not m:
            return None, "no theorem"
        doc, body = m[1] or "", m[2]
        e = from_lean(body)
        if valid(e):
            return e, "proof"
        d = from_docstring(doc) if "witness is in the proof" not in doc else None
        if valid(d) and d[1] is not None:
            return d, "docstring"
        seen: set[str] = set()

        def follow(t: str, depth: int):
            e = from_ones(t)
            if valid(e):
                return e
            for w in re.findall(r"[A-Za-z_][\w.']*", t.split(":=", 1)[-1]):
                if w in seen or len(w) < 4 or w in ("simp", "real", "complex"):
                    continue
                seen.add(w)
                b = self.lemma(w, module)
                if b and len(b) < 20000 and re.search(r"¬|String|env", b):
                    e = from_lean(b)
                    if valid(e):
                        return e
                    if depth < 2:
                        e = follow(b, depth + 1)
                        if e:
                            return e
            return None
        e = follow(body, 0)
        if e:
            return e, "lemma"
        return (d, "docstring") if valid(d) else (None, "unread")
