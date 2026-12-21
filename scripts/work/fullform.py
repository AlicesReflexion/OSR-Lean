"""A small reader for the FullForm terms of the Rubi rule lists in `data/`.

Only what the work lists need: a tree of heads and atoms, the heads a term
uses, its size, and which exponents its conditions force to be integers. It
never decides anything about a rule's meaning; the Lean statement does.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field

TOKEN = re.compile(r"[\[\],{}]|[^\[\],{}]+")


@dataclass
class Term:
    head: str
    args: list["Term"] = field(default_factory=list)
    atom: bool = False

    def walk(self):
        yield self
        for a in self.args:
            yield from a.walk()


def parse(text: str) -> Term:
    """Parse one FullForm term. `{a, b}` is read as `List[a, b]`."""
    tokens = [t.strip() for t in TOKEN.findall(text) if t.strip()]
    pos = 0

    def term() -> Term:
        nonlocal pos
        tok = tokens[pos]
        pos += 1
        if tok == "{":
            return Term("List", seq("}"))
        node = Term(tok, atom=True)
        if pos < len(tokens) and tokens[pos] == "[":
            pos += 1
            node = Term(tok, seq("]"))
        return node

    def seq(close: str) -> list[Term]:
        nonlocal pos
        out: list[Term] = []
        while pos < len(tokens) and tokens[pos] != close:
            if tokens[pos] == ",":
                pos += 1
                continue
            out.append(term())
        pos += 1
        return out

    return term()


def safe_parse(text: str) -> Term | None:
    try:
        return parse(text)
    except (IndexError, RecursionError):
        return None


def symbol(atom: str) -> str:
    """The metavariable name of a pattern atom: `m_`, `m.`, `m_.` → `m`."""
    return atom.rstrip("_.").split("_")[0]


def heads(t: Term | None) -> list[str]:
    return [n.head for n in t.walk() if not n.atom] if t else []


def size(t: Term | None) -> int:
    return sum(1 for _ in t.walk()) if t else 0


def count_head(t: Term | None, name: str) -> int:
    return sum(1 for n in t.walk() if n.head == name and not n.atom) if t else 0


def is_number(atom: str) -> bool:
    return bool(re.fullmatch(r"-?\d+", atom))


def exponent_symbols(pattern: Term | None) -> tuple[set[str], bool]:
    """Metavariables in the exponents of `pattern`'s powers, and whether some
    exponent is a non-integer constant (such as `Rational[1, 2]`)."""
    syms: set[str] = set()
    fractional_literal = False
    if pattern is None:
        return syms, False
    for n in pattern.walk():
        if n.head == "Power" and not n.atom and len(n.args) == 2:
            e = n.args[1]
            if e.atom:
                if not is_number(e.head):
                    syms.add(symbol(e.head))
                continue
            if any(m.head == "Rational" for m in e.walk()):
                fractional_literal = True
            syms.update(symbol(m.head) for m in e.walk() if m.atom and not is_number(m.head))
    syms.discard("x")
    return syms, fractional_literal


INTEGER_TESTS = {"IntegerQ", "IGtQ", "ILtQ", "IGeQ", "ILeQ", "IntegersQ"}


def integer_forced(conditions: Term | None) -> set[str]:
    """Metavariables that a top-level condition forces to be integers."""
    out: set[str] = set()
    if conditions is None:
        return out
    for c in conditions.args if conditions.head == "List" else [conditions]:
        if c.head in INTEGER_TESTS and c.args:
            items = c.args if c.head == "IntegersQ" else (
                c.args[0].args if c.args[0].head == "List" else [c.args[0]])
            out.update(symbol(i.head) for i in items if i.atom)
        elif c.head == "EqQ" and len(c.args) == 2 and c.args[0].atom and c.args[1].atom \
                and is_number(c.args[1].head):
            out.add(symbol(c.args[0].head))
    return out
