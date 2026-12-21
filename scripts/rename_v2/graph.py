"""Declarations, ranges and resolved references of the old tree, from `.ilean` files."""
from __future__ import annotations

import json
from dataclasses import dataclass, field
from pathlib import Path


@dataclass
class Decl:
    name: str
    module: str
    range: tuple  # 0-based start line, start col, end line, end col (docstring included)
    selection: tuple
    uses: set = field(default_factory=set)       # names of OSR constants it references
    used_by: set = field(default_factory=set)


@dataclass
class Usage:
    module: str
    span: tuple  # line, col, end line, end col (0-based)
    target: str
    within: str | None


def load(ilean_dir: Path, prefix: str = "OSR"):
    decls: dict[str, Decl] = {}
    usages: list[Usage] = []
    for p in sorted(ilean_dir.rglob("*.ilean")):
        data = json.loads(p.read_text())
        mod = data["module"]
        if not mod.startswith(prefix):
            continue
        for name, r in data.get("decls", {}).items():
            decls[name] = Decl(name, mod, tuple(r[:4]), tuple(r[4:8]))
        for key, v in data.get("references", {}).items():
            k = json.loads(key)
            c = k.get("c")
            if not c:
                continue
            target = c["n"]
            dfn = v.get("definition")
            if dfn and c.get("m") == mod and target not in decls:
                # `decls` of an .ilean is not complete; the range is found from the source
                decls[target] = Decl(target, mod, None, tuple(dfn[:4]))
            for u in v.get("usages") or []:
                usages.append(Usage(mod, tuple(u[:4]), target, u[4] if len(u) > 4 else None))
    for u in usages:
        if u.target in decls and u.within in decls and u.within != u.target:
            decls[u.within].uses.add(u.target)
            decls[u.target].used_by.add(u.within)
    return decls, usages
