"""Change the conditions of rule definitions, as text."""
from __future__ import annotations

import re

from lean_files import IDENT, Block, Library

FIELD = re.compile(r"\bconditions\s*:=\s*")
WITH = re.compile(r":=\s*\{\s*([\w.']+)\s+with\b")


def value_end(text: str, start: int) -> int:
    """The end of the field value that begins at `start`."""
    depth, i = 0, start
    while i < len(text):
        c = text[i]
        if c == '"':
            i = text.index('"', i + 1)
        elif c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            if depth == 0:
                return i
            depth -= 1
        elif depth == 0 and (c == ";" or re.match(r"(?:,\s*|\n\s*)\w+\s*:=", text[i:])
                             or text.startswith("\n\n", i)):
            return i
        i += 1
    return i


def base(b: Block) -> str | None:
    """X of `{ X with … }`, or of a definition `:= X`."""
    m = WITH.search(b.text) or re.search(r"CRule\s*:=\s*([\w.']+)\s*$", b.text.rstrip())
    return m[1] if m else None


def conditions(b: Block, lib: Library) -> str:
    """The conditions of a rule definition, as an expression."""
    m = FIELD.search(b.text)
    if m:
        return b.text[m.end():value_end(b.text, m.end())].strip()
    x = base(b)
    if x is None:
        if not re.search(r"CRule\s+where\b", b.text):
            raise ValueError(f"no conditions found in {b.name}")
        return "[]"
    c = lib.resolve(x, b)
    return conditions(c, lib) if lib.is_rule(c) and FIELD.search(c.text) is None else f"{c.name}.conditions"


def set_conditions(b: Block, value: str) -> str:
    text = b.text
    m = FIELD.search(text)
    if m:
        end = value_end(text, m.end())
        while text[end - 1].isspace():
            end -= 1
        return text[:m.end()] + value + text[end:]
    if re.search(r"CRule\s+where\b", text):
        first = "priority" if "\n  priority :=" in text else "independent"
        out = re.sub(rf"\n  (?={first} :=)",
                     lambda _: f"\n  conditions := {value}\n  ", text, count=1)
        if out == text:
            raise ValueError(f"no place for the conditions of {b.name}")
        return out
    if WITH.search(text):
        k = text.rindex("}")
        return text[:k].rstrip() + f",\n  conditions := {value} }}" + text[k + 1:]
    m = re.search(r"CRule\s*:=\s*(\S.*?)(\s*)$", text, re.S)
    whole = m[1] if re.fullmatch(r"[\w.']+", m[1]) else f"({m[1]})"
    return text[:m.start(1)] + f"{{ {whole} with\n  conditions := {value} }}" + m[2]


def append(value: str, new: list[str]) -> str:
    if value.startswith("[") and value_end(value, 1) == len(value) - 1:
        if value[1:-1].strip():
            return value[:-1].rstrip() + "".join(f",\n    {c}" for c in new) + "]"
        return "[" + ",\n    ".join(new) + "]"
    return f"{value} ++\n    [{', '.join(new)}]"


def in_scope(value: str, source: Block, b: Block, lib: Library) -> str:
    """The conditions of `source`, with full names where `b` would read a name in another way."""
    def name(m: re.Match) -> str:
        c = lib.resolve(m[0], source)
        return m[0] if c is None or lib.resolve(m[0], b) is c else "_root_." + c.name
    return "".join(p if p.startswith('"') else IDENT.sub(name, p) for p in re.split(r'("[^"]*")', value))


def freeze(b: Block, old: dict[str, str], lib: Library) -> str | None:
    """A definition built from rules in `old` (full name -> their conditions), with the conditions
    it had; None if it does not depend on theirs."""
    text = b.text
    uses = False

    def literal(m: re.Match) -> str:
        nonlocal uses
        t = m[0]
        if t.endswith(".conditions"):
            c = lib.resolve(t.removesuffix(".conditions"), b)
            if c is not None and c.name in old:
                uses = True
                v = in_scope(old[c.name], c, b, lib)
                return v if v.startswith("[") and value_end(v, 1) == len(v) - 1 else f"({v})"
        return t
    parts = re.split(r'("[^"]*"|/-.*?-/)', text, flags=re.S)
    text = "".join(p if p.startswith(('"', "/-")) else IDENT.sub(literal, p) for p in parts)
    if FIELD.search(text):
        return text if uses else None
    x = base(b)
    c = lib.resolve(x, b) if x else None
    if c is not None and c.name in old:
        return set_conditions(b, in_scope(old[c.name], c, b, lib))
    return None
