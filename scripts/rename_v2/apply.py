#!/usr/bin/env python3
"""Apply the core v2 layout and rename (docs/core-v2.md, "Layout and names").

    python3 scripts/rename_v2/apply.py [--out DIR] [--dry-run]

Inputs: `data/rename-v2.tsv` and `data/layout-v2.tsv` (from `plan.py`), and the `.ilean` files
of a build of the old tree (`.lake/ilean-cd398a4`): declaration ranges and every resolved
constant reference with its position.  Renaming works on resolved references, not on text, so
short names under `open`/`namespace` and the ``` ``name ``` literals are all found.

Placement:

* every catalogue theorem goes to its rule's proofs module (`OSR/Rubi/C<n>/S<sec>/Proofs<k>`)
  under its new name;
* every hand-written rule declaration (not one the generator writes) goes to its rule's proofs
  module under its new name;
* every other declaration of a module that held catalogue items (a helper) goes, under its new
  name `OSR.Rubi.S<sec>.<short name>`, to the module of its users when they are all in one
  module, else to the `Lemmas` module of the lowest section above all of them
  (`OSR/Rubi/C<n>/S<sec>/Lemmas.lean`), else to `OSR/Toolkit/<old module>.lean`; a helper
  used by a module that does not move stays importable from there;
* catalogue lists (`entries…`, `catalogPart…`, records) are dropped: the exporter discovers
  proofs by name.

Every moved declaration keeps the context it was elaborated in: the `open`s, `variable`s, local
macros and `set_option`s in effect at its old position are written around it.  Imports are
computed from the constants each new module uses.  No aliases are kept; old files that are left
empty are deleted.
"""
from __future__ import annotations

import argparse
import collections
import difflib
import subprocess
import json
import re
import shutil
import sys
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import graph  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
ILEAN = ROOT / ".lake" / "ilean-cd398a4"

CATALOGUE_NAME = re.compile(
    r"\.(entries\w*|catalogPart\w*|catalog\w*|integrationEntries\w*|fractionalRecords\w*|"
    r"records\w*|\w*_wellFormed|unsupported\w*|stated\w*Entries\w*)$")

PREFIX_LINE = re.compile(r"^\s*(set_option\s+\S+\s+\S+\s+in|open\s+[^\n]*\s+in|omit\s+[^\n]*\s+in|"
                         r"include\s+[^\n]*\s+in|"
                         r"attribute\s+\[[^\]]*\]\s+[^\n]*\s+in|@\[[^\]]*\])\s*$")


# ---------------------------------------------------------------- source positions

def utf16_to_index(line: str, col16: int) -> int:
    """The code point index of a UTF-16 column (Lean's LSP positions)."""
    n = 0
    for i, ch in enumerate(line):
        if n >= col16:
            return i
        n += 2 if ord(ch) > 0xFFFF else 1
    return len(line)


@dataclass
class Source:
    module: str
    path: Path
    lines: list[str]

    def offset(self, line: int, col16: int) -> int:
        """Character offset of a (0-based line, UTF-16 column) position."""
        base = sum(len(l) + 1 for l in self.lines[:line])
        return base + utf16_to_index(self.lines[line], col16) if line < len(self.lines) else base

    @property
    def text(self) -> str:
        return "\n".join(self.lines)


def module_path(module: str) -> Path:
    return ROOT / (module.replace(".", "/") + ".lean")


# ---------------------------------------------------------------- context of a position

SCOPE_OPEN = re.compile(r"^(namespace|section|noncomputable\s+section|@\[expose\]\s+public\s+section|"
                        r"public\s+section)\b\s*([\w.]*)")
SCOPE_END = re.compile(r"^end\b")
CONTEXT_LINE = re.compile(r"^(open\s|variable\s|variable$|set_option\s|local\s+(macro|syntax|notation|"
                          r"infix|elab|instance|attribute)|macro_rules|local\s+macro_rules|"
                          r"attribute\s+\[local)")


def context_at(src: Source, line: int) -> list[str]:
    """The top-level `open`, `variable`, `set_option` and local macro commands in effect at a
    line, with their continuation lines, in order (scopes closed before it are dropped)."""
    scopes: list[list[str]] = [[]]
    i = 0
    while i < min(line, len(src.lines)):
        l = src.lines[i]
        if SCOPE_OPEN.match(l) and not l.rstrip().endswith(" in"):
            scopes.append([])
            i += 1
            continue
        if SCOPE_END.match(l):
            if len(scopes) > 1:
                scopes.pop()
            i += 1
            continue
        if CONTEXT_LINE.match(l) and not re.search(r"\sin\s*$", l):
            block = [l]
            j = i + 1
            while j < len(src.lines) and (src.lines[j].startswith((" ", "\t", "|")) and
                                          src.lines[j].strip()):
                block.append(src.lines[j])
                j += 1
            scopes[-1].append("\n".join(block))
            i = j
            continue
        i += 1
    return [c for s in scopes for c in s]


# ---------------------------------------------------------------- plan

@dataclass
class Placement:
    module: str
    name: str
    kind: str  # theorem, rule, helper, keep, drop


def load_renames():
    ren = {}
    for line in (ROOT / "data" / "rename-v2.tsv").read_text().splitlines():
        if line.startswith("#") or not line.strip():
            continue
        old, new, oldmod, newmod, kind = line.split("\t")
        ren[old] = (new, newmod, kind)
    return ren


def section_of(module: str) -> str | None:
    m = re.match(r"OSR\.Rubi\.C\d+\.(S[\w]+)\.", module + ".")
    return m.group(1) if m else None


def chapter_of(module: str) -> str | None:
    m = re.match(r"OSR\.Rubi\.(C\d+)\.", module)
    return m.group(1) if m else None


def section_parts(sec: str) -> list[str]:
    return sec[1:].removesuffix("List").split("_")


def lca_lemmas(modules: set[str]) -> str | None:
    secs = [section_of(m) for m in modules]
    if any(s is None for s in secs):
        return None
    chapters = {chapter_of(m) for m in modules}
    if len(chapters) != 1:
        return None
    parts = [section_parts(s) for s in secs]
    common = []
    for xs in zip(*parts):
        if len(set(xs)) == 1:
            common.append(xs[0])
        else:
            break
    if not common:
        return None
    ch = chapters.pop()
    same = len(set(secs)) == 1
    sec = secs[0] if same else "S" + "_".join(common)
    return f"OSR.Rubi.{ch}.{sec}.Lemmas"


def short(name: str) -> str:
    if name.startswith("_private."):
        name = name.split(".0.", 1)[1]
    return name.rsplit(".", 1)[-1]



def load_layout():
    rows = {}
    for line in (ROOT / "data" / "layout-v2.tsv").read_text().splitlines():
        if line.startswith(("#", "id\t")) or not line.strip():
            continue
        cols = line.split("\t")
        rows[cols[4]] = cols
    return rows


VARIANT_DEF = re.compile(r":\s*(?:OSR\.)?(?:Calculus\.)?CRule\s*:=\s*\{\s*[\w.']+\s+with|"
                         r"id\s*:=\s*[\w.']+\.id\s*\+\+")


def plan(decls, renames, sources):
    """Placement of every declaration of the modules that move."""
    layout = load_layout()
    moving = {decls[n].module for n in renames if n in decls}
    # a library module that imports a moving one (transitively) moves too: what it holds
    # are helpers, catalogue lists and records, placed like the rest
    imports = {m: re.findall(r"^(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)", src.text, re.M)
               for m, src in sources.items()}
    changed = True
    while changed:
        changed = False
        for m, ims in imports.items():
            if m not in moving and m.startswith("OSR.") and any(i in moving for i in ims):
                moving.add(m)
                changed = True
    place: dict[str, Placement] = {}
    for n, (new, newmod, kind) in renames.items():
        if n not in decls:
            continue
        if kind == "rule":
            text = decl_text(sources[decls[n].module], decls[n])
            last = new.rsplit(".", 1)[-1].lower()
            if (VARIANT_DEF.search(text) or "nondegenerate" in last or "corrected" in last) \
                    and new in layout:
                place[n] = Placement(layout[new][3], new, "variant")
            else:
                place[n] = Placement(newmod, new, "rule")
        else:
            place[n] = Placement(newmod, new, kind)
    helpers = [n for n, d in decls.items() if d.module in moving and n not in place]
    order = topo_users_first(helpers, decls)
    fixed: dict[str, str] = {}

    dropped = {n for n in helpers if CATALOGUE_NAME.search("." + short(n))}
    grow = True
    while grow:
        grow = False
        for n in helpers:
            if n not in dropped and any(u in dropped or (place.get(u) and place[u].kind == "drop")
                                        for u in decls[n].uses):
                dropped.add(n)
                grow = True

    def place_helpers():
        pending = []
        for n in order:
            d = decls[n]
            if n in dropped or n.split(".")[-1].startswith("_aux_") or \
                n.split(".")[-1] == "_example":
                place[n] = Placement("", n, "drop")
                continue
            if n in fixed:
                place[n] = Placement(fixed[n], "", "helper")
                continue
            targets, keep = set(), False
            for u in d.used_by:
                pu = place.get(u)
                if pu is None:
                    keep = True
                    continue
                if pu.kind != "drop":
                    targets.add(pu.module)
            if keep:
                target = "OSR.Toolkit." + d.module.split(".")[-1]
            elif len(targets) == 1:
                target = next(iter(targets))
            elif targets:
                target = lca_lemmas(targets) or ("OSR.Toolkit." + d.module.split(".")[-1])
            else:
                pending.append(n)
                continue
            place[n] = Placement(target, "", "helper")
        return pending

    pending = place_helpers()
    counts = collections.defaultdict(collections.Counter)
    for n, p in place.items():
        if p.kind in ("theorem", "variant", "helper") and n in decls:
            counts[decls[n].module][p.module] += 1
    for n in pending:
        mod = decls[n].module
        c = counts.get(mod)
        fixed[n] = c.most_common(1)[0][0] if c else "OSR.Toolkit." + mod.split(".")[-1]
    for n in order:
        place.pop(n, None)
    assert not place_helpers()
    # What a statement uses is a definition the statements need: it goes, with everything it
    # uses, to a statement support module, which imports no proofs.
    work = [n for n, p in place.items() if p.module.endswith(".Stated")]
    seen = set(work)
    while work:
        n = work.pop()
        for u in decls[n].uses:
            p = place.get(u)
            if p is None or p.kind != "helper" or u in seen:
                continue
            seen.add(u)
            if not p.module.endswith(".Stated"):
                p.module = "OSR.Toolkit.Statements." + decls[u].module.split(".")[-1]
            work.append(u)
    # `@[local simp]` declarations act on the rest of their file: each becomes a plain theorem in
    # one module per old file, and every moved declaration of that file gets an
    # `attribute [local simp]` line for it (Transformer.context_for)
    for n, p in place.items():
        if p.kind != "helper" or n not in decls:
            continue
        d = decls[n]
        head = decl_text(sources[d.module], d)[:200]
        if re.match(r"\s*@\[local simp\]", head):
            p.module = "OSR.Toolkit.LocalSimp." + d.module.split(".")[-1]
            p.kind = "helper"
            LOCAL_SIMP.setdefault(d.module, []).append(n)
    break_cycles(place, decls)
    return place, moving


LOCAL_SIMP: dict[str, list[str]] = {}


def module_edges(place, decls):
    """Module → module → one witness (declaration, used declaration)."""
    edges = collections.defaultdict(dict)
    for n, p in place.items():
        if p.kind == "drop" or n not in decls:
            continue
        for u in decls[n].uses:
            q = place.get(u)
            if q is None or q.kind == "drop" or q.module == p.module:
                continue
            edges[p.module].setdefault(q.module, []).append((n, u))
    return edges


def fixed_place(module: str) -> bool:
    return module.endswith(".Stated") or module.startswith("OSR.Toolkit.Statements.")


def break_cycles(place, decls, rounds: int = 200):
    """Move helpers until the modules form no import cycle: along a cycle edge X → Y made by
    `n` (in X) using `u` (in Y), a movable `u` moves down into X, else a movable `n` moves up
    into Y.  Statements and catalogue theorems never move."""
    movable = lambda n: place[n].kind in ("helper",)
    for _ in range(rounds):
        edges = module_edges(place, decls)
        g = {m: set(t) for m, t in edges.items()}
        cyc = cycles(g)
        if not cyc:
            return
        moved = 0
        for comp in cyc:
            cs = set(comp)
            done = False
            for x in sorted(cs):
                for y, wit in sorted(edges.get(x, {}).items()):
                    if y not in cs:
                        continue
                    # is there a path back from y to x? (inside the component: yes)
                    for n, u in wit:
                        if movable(u) and not fixed_place(place[u].module) and not fixed_place(x):
                            place[u].module = x
                            moved += 1
                            done = True
                        elif movable(n) and not fixed_place(y) and not fixed_place(place[n].module):
                            place[n].module = y
                            moved += 1
                            done = True
                    if done:
                        break
                if done:
                    break
        if not moved:
            return


def namespace_of(module: str) -> str:
    sec = section_of(module)
    if sec:
        return f"OSR.Rubi.{sec}"
    if module.startswith("OSR.Toolkit.Statements."):
        return "OSR.Toolkit.Statements"
    return "OSR.Toolkit"


def name_helpers(place, decls, sources):
    """New names of helpers: the new namespace plus the name as declared (`Helpers.repo`)."""
    for n, p in place.items():
        if p.kind != "helper":
            continue
        d = decls[n]
        src = sources[d.module]
        declared = src.slice(d.selection)
        if declared.startswith("_root_.") or re.match(r"[A-Z]", declared) and "." in declared \
                and declared.split(".")[0] != "Helpers":
            # `PowerLaws.defined_add` extends a type's namespace (dot notation): kept as is
            p.name = declared.removeprefix("_root_.") if declared.startswith("_root_.") else \
                (n.split(".0.", 1)[1] if private_old(n) else n)
            p.kind = "helper-fixed"
            continue
        p.name = namespace_of(p.module) + "." + declared
    taken = collections.Counter(p.name for p in place.values() if p.kind not in ("drop",))
    for n, p in place.items():
        if p.kind == "helper" and taken[p.name] > 1:
            ns, sname = p.name.rsplit(".", 1)
            tag = decls[n].module.split(".")[-1]
            p.name = f"{ns}.{tag[:1].lower()}{tag[1:]}_{sname}"
    return place


TYPE_NAMESPACES = {"Expr", "CRule", "Cond", "Interp", "Rule", "Shape", "Calc", "OMObject",
                   "Real", "Complex", "List", "Nat", "Int", "Rat", "Option", "Fin", "Finset",
                   "Set", "Polynomial", "Ext", "HeadSem", "Meaning", "Subst", "PowerExt"}


def topo_users_first(names, decls):
    names = set(names)
    seen, out = set(), []

    def visit(n):
        stack = [(n, iter(sorted(decls[n].used_by)))]
        seen.add(n)
        while stack:
            cur, it = stack[-1]
            for u in it:
                if u in names and u not in seen:
                    seen.add(u)
                    stack.append((u, iter(sorted(decls[u].used_by))))
                    break
            else:
                stack.pop()
                out.append(cur)

    for n in sorted(names):
        if n not in seen:
            visit(n)
    return list(reversed(out))


# ---------------------------------------------------------------- text of declarations

ILEAN_COMMIT = "cd398a4"
# The Mathlib a proof module sees.  Before the narrowing every module saw all of Mathlib through
# OSR.Registry; proofs and lemmas now import this list (scripts/rename_v2/mathlib-imports.txt).
MATHLIB_MODULE = "OSR.Toolkit.MathlibImports"
_changed_since = None


def changed_since() -> set[str]:
    global _changed_since
    if _changed_since is None:
        out = subprocess.run(["git", "diff", "--name-only", ILEAN_COMMIT, "--", "OSR", "OSRTest"],
                             cwd=ROOT, capture_output=True, text=True, check=True).stdout
        _changed_since = set(out.split())
    return _changed_since


class Src:
    """A source file.  Positions in the .ilean files are positions in the file as it was at
    `ILEAN_COMMIT`; a file changed since is read now and positions are carried over line by
    line (unchanged lines keep their text)."""

    def __init__(self, module: str):
        self.module = module
        self.path = module_path(module)
        self.text = self.path.read_text()
        self.lines = self.text.split("\n")
        self.starts = [0]
        for l in self.lines:
            self.starts.append(self.starts[-1] + len(l) + 1)
        self.line_map = None
        rel_path = str(self.path.relative_to(ROOT))
        if rel_path in changed_since():
            try:
                old = subprocess.run(["git", "show", f"{ILEAN_COMMIT}:{rel_path}"], cwd=ROOT,
                                     capture_output=True, text=True, check=True).stdout
            except subprocess.CalledProcessError:
                old = None
            if old is not None and old != self.text:
                sm = difflib.SequenceMatcher(None, old.split("\n"), self.lines, autojunk=False)
                m = {}
                for a, b, n in sm.get_matching_blocks():
                    for k in range(n):
                        m[a + k] = b + k
                self.line_map = m

    def map_line(self, line: int) -> int:
        if self.line_map is None:
            return line
        if line in self.line_map:
            return self.line_map[line]
        k = line
        while k > 0 and k not in self.line_map:
            k -= 1
        return self.line_map.get(k, 0) + (line - k)

    def off(self, line: int, col16: int) -> int:
        if line >= len(self.lines):
            return len(self.text)
        return self.starts[line] + utf16_to_index(self.lines[line], col16)

    def slice(self, r) -> str:
        return self.text[self.off(r[0], r[1]):self.off(r[2], r[3])]


def decl_text(src: Src, d) -> str:
    if d.range is None:
        fill_range(src, d)
    return src.slice(d.range)


COMMAND_START = re.compile(r"^(?:@\[|/--|(?:private|protected|noncomputable|partial|unsafe|"
                           r"nonrec|public|meta)\s|theorem|lemma|def|abbrev|instance|structure|"
                           r"inductive|class|example|opaque|axiom)")


def fill_range(src: Src, d):
    """The range of a declaration the .ilean gives only a name position for: back to the line
    its command starts on, on to the line before the next top-level command."""
    line = d.selection[0]
    while line > 0 and not COMMAND_START.match(src.lines[line]):
        line -= 1
    end = d.selection[0] + 1
    while end < len(src.lines):
        l = src.lines[end]
        if l and not l[0].isspace() and not l.startswith((")", "]", "}", "|", "--")):
            break
        end += 1
    while end - 1 > d.selection[0] and not src.lines[end - 1].strip():
        end -= 1
    d.range = (line, 0, end - 1, len(src.lines[end - 1]))


def decl_extent(src: Src, d) -> tuple[int, int]:
    """Character extent of a declaration with its prefix lines (`set_option … in`,
    attributes, a doc comment above the range)."""
    if d.range is None:
        fill_range(src, d)
    start = src.off(d.range[0], 0)
    line = d.range[0]
    while line > 0:
        prev = src.lines[line - 1]
        if PREFIX_LINE.match(prev):
            line -= 1
            continue
        if prev.rstrip().endswith("-/"):
            j = line - 1
            while j >= 0 and "/--" not in src.lines[j] and "/-!" not in src.lines[j]:
                j -= 1
            if j >= 0 and "/--" in src.lines[j]:
                line = j
                continue
        break
    start = src.off(line, 0)
    end = src.off(d.range[2], d.range[3])
    return start, end


# ---------------------------------------------------------------- scopes

def scope_at(src: Src, line: int) -> str:
    """The namespace in effect at a line."""
    stack: list[tuple[str, str]] = []
    for l in src.lines[:line]:
        m = re.match(r"^namespace\s+([\w.]+)", l)
        if m:
            stack.append(("ns", m.group(1)))
            continue
        if re.match(r"^(noncomputable\s+)?section\b|^@\[expose\]\s+public\s+section|^public\s+section", l):
            stack.append(("sec", ""))
            continue
        if re.match(r"^end\b", l) and stack:
            stack.pop()
    return ".".join(n for k, n in stack if k == "ns")


def rel(full: str, ns: str) -> str:
    """The shortest way to write `full` inside namespace `ns` by namespace nesting."""
    parts = ns.split(".") if ns else []
    for i in range(len(parts), 0, -1):
        p = ".".join(parts[:i])
        if full.startswith(p + "."):
            rest = full[len(p) + 1:]
            # a name whose first component is itself a namespace inside ns is ambiguous
            return rest
    return full


def resolved_by_nesting(text: str, full: str, ns: str) -> bool:
    parts = ns.split(".") if ns else []
    for i in range(len(parts), -1, -1):
        p = ".".join(parts[:i])
        if (p + "." + text if p else text) == full:
            return True
    return False


SYNTAX_DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(local\s+|scoped\s+)?(syntax|macro_rules|macro|"
                         r"notation|infixl?|infixr|prefix|postfix|elab|elab_rules|declare_syntax_cat)\b")


# ---------------------------------------------------------------- the transformation

@dataclass
class Chunk:
    name: str               # old full name of the top-level declaration
    module: str             # old module
    start: int
    end: int
    text: str = ""
    context: tuple = ()
    target: str = ""        # new module
    order: tuple = ()
    needs: set = field(default_factory=set)  # modules its context names
    need_names: dict = field(default_factory=dict)


def private_old(n: str) -> bool:
    return n.startswith("_private.")


def edit(text: str, edits: list[tuple[int, int, str]], base: int) -> str:
    """Apply non-overlapping (start, end, replacement) edits given in file offsets."""
    out, pos = [], base
    for s, e, r in sorted(edits):
        if s < pos:
            continue
        out.append(text[pos - base:s - base])
        out.append(r)
        pos = e
    out.append(text[pos - base:])
    return "".join(out)


class Transformer:
    def __init__(self, ilean: Path):
        self.decls, usages = graph.load(ilean)
        self.renames = load_renames()
        self.usages = collections.defaultdict(list)
        for u in usages:
            self.usages[u.module].append(u)
        self.sources: dict[str, Src] = {}
        mods = {d.module for d in self.decls.values()}
        for top in ("OSR", "OSRTest"):
            for f in (ROOT / top).rglob("*.lean"):
                mods.add(".".join(f.relative_to(ROOT).with_suffix("").parts))
        for m in mods:
            if module_path(m).exists():
                self.sources[m] = Src(m)
        # carry .ilean positions over to the files as they are now
        for d in self.decls.values():
            src = self.sources.get(d.module)
            if src is None or src.line_map is None:
                continue
            if d.range is not None:
                d.range = (src.map_line(d.range[0]), d.range[1], src.map_line(d.range[2]), d.range[3])
            d.selection = (src.map_line(d.selection[0]), d.selection[1],
                           src.map_line(d.selection[2]), d.selection[3])
        for m, us in self.usages.items():
            src = self.sources.get(m)
            if src is None or src.line_map is None:
                continue
            for u in us:
                u.span = (src.map_line(u.span[0]), u.span[1], src.map_line(u.span[2]), u.span[3])
        self.place, self.moving = plan(self.decls, self.renames, self.sources)
        self.place = name_helpers(self.place, self.decls, self.sources)
        self.report = collections.Counter()
        self.notes: list[str] = []

    # names -----------------------------------------------------------------

    def new_name(self, n: str) -> str | None:
        p = self.place.get(n)
        if p is None or p.kind == "drop":
            return None
        return p.name

    def new_module(self, n: str) -> str | None:
        p = self.place.get(n)
        if p is None:
            return None if self.decls[n].module in self.moving else self.decls[n].module
        return None if p.kind == "drop" else p.module

    # reference edits -------------------------------------------------------------

    def usage_index(self, src: Src):
        cache = self.__dict__.setdefault("_uidx", {})
        if src.module not in cache:
            us = sorted(self.usages.get(src.module, ()), key=lambda u: (u.span[0], u.span[1]))
            cache[src.module] = (us, [src.off(u.span[0], u.span[1]) for u in us])
        return cache[src.module]

    def ref_edits(self, src: Src, lo: int, hi: int, old_ns_of, new_ns: str | None):
        """Edits renaming the references in [lo, hi) of a source file.  `new_ns` is the
        namespace the text is written in afterwards (None: unchanged)."""
        edits = []
        us, offs = self.usage_index(src)
        import bisect
        for k in range(bisect.bisect_left(offs, lo), bisect.bisect_left(offs, hi)):
            u = us[k]
            s = offs[k]
            e = src.off(u.span[2], u.span[3])
            text = src.text[s:e]
            if not re.fullmatch(r"[\w.'!?₀-₉ℝℂ_]+", text):
                continue
            if s > 0 and src.text[s - 1] == "." or "." in text and not self.decls.get(u.target) \
                    and False:
                # generalized field notation (`L.defined_add`): resolved through the type
                continue
            target = u.target
            old_ns = old_ns_of(u.span[0])
            ns = old_ns if new_ns is None else new_ns
            visible = target.split(".0.", 1)[1] if private_old(target) else target
            new = self.new_name(target)
            if target in self.fields and "." not in text:
                # a structure field written by its own name (`{ pow_ne := … }`, `with`)
                continue
            if new is not None and new != target:
                edits.append((s, e, rel(new, ns)))
            elif new is not None and self.place[target].kind == "helper-fixed" and text != new:
                edits.append((s, e, "_root_." + new))
            elif new is None and target in self.place:
                self.report["reference to a dropped declaration"] += 1
            elif new_ns is not None and target not in self.place and \
                    self.captured(text, new_ns, visible):
                # a declaration that stays, written short, would now resolve to a moved one
                edits.append((s, e, "_root_." + visible))
            elif new_ns is not None and resolved_by_nesting(text, visible, old_ns) \
                    and text != visible:
                edits.append((s, e, rel(visible, ns)))
        return edits + self.unrecorded(src, lo, hi, edits)

    def unrecorded(self, src: Src, lo: int, hi: int, edits) -> list:
        """Occurrences the .ilean files do not record (the alternatives of `first` that were
        not taken, for example) of a name renamed elsewhere in the same range: renamed alike."""
        seen: dict[str, set[str]] = collections.defaultdict(set)
        spans = set()
        for s, e, new in edits:
            old = src.text[s:e]
            if "." not in old:
                seen[old].add(new)
            spans.add(s)
        rep = {k: next(iter(v)) for k, v in seen.items() if len(v) == 1 and len(k) > 1}
        if not rep:
            return []
        out = []
        text = src.text
        pat = re.compile(r"(?<![\w.'])(" + "|".join(map(re.escape, sorted(rep, key=len, reverse=True)))
                         + r")(?![\w'])")
        for m in pat.finditer(text, lo, min(hi, len(text))):
            if m.start() in spans or re.match(r"\s*:=", text[m.end():m.end() + 40]):
                # a field or binder of the same name, not the declaration
                continue
            if m.group(1) in self.field_short:
                continue
            out.append((m.start(), m.end(), rep[m.group(1)]))
            self.report["unrecorded occurrences renamed"] += 1
        return out

    def captured(self, text: str, ns: str, visible: str) -> bool:
        """Whether `text`, written in namespace `ns`, names a moved declaration (other than
        `visible`) through `ns` or one of its parents."""
        if not hasattr(self, "_new_names"):
            self._new_names = {p.name for p in self.place.values() if p.kind != "drop"}
        parts = ns.split(".")
        for k in range(len(parts), 0, -1):
            cand = ".".join(parts[:k]) + "." + text
            if cand != visible and cand in self._new_names:
                return True
        return False

    # chunks ---------------------------------------------------------------------

    def chunks_of(self, module: str) -> tuple[list[Chunk], list[str], list[str]]:
        """Top-level declarations of a moving module, its global syntax commands, and the
        top-level commands that are neither (reported)."""
        src = self.sources[module]
        for d in self.by_module.get(module, ()):
            if d.range is None:
                fill_range(src, d)
        ds = sorted(self.by_module.get(module, ()),
                    key=lambda d: (d.range[0], d.range[1], -d.range[2]))
        chunks: list[Chunk] = []
        syntax: list[str] = []
        local_kw = set(re.findall(r'^\s*local\s+(?:syntax|macro)\s+(?:\(name\s*:=\s*\w+\)\s*)?"([^"]+)"',
                                  src.text, re.M))

        def is_local_rules(block: str) -> bool:
            kws = re.findall(r"\(\w+\|\s*([^\s$\[(]+)", block)
            return bool(kws) and any(k in local_kw for k in kws)
        covered: list[tuple[int, int]] = []
        for d in ds:
            start, end = decl_extent(src, d)
            if chunks and start < chunks[-1].end and end <= chunks[-1].end + 1:
                # nested (a `where` helper, a structure field): follows its parent
                parent = chunks[-1].name
                p, pp = self.place.get(d.name), self.place.get(parent)
                if p and pp and p.kind != "drop" and pp.kind != "drop":
                    p.module = pp.module
                    if p.kind in ("helper", "helper-fixed"):
                        rest = d.name[len(parent):] if d.name.startswith(parent) else ""
                        if rest.startswith("."):
                            p.name = pp.name + rest
                continue
            if covered and start < covered[-1][1]:
                continue
            body = src.text[start:end]
            covered.append((start, end))
            first = body.lstrip().split("\n", 1)[0]
            if SYNTAX_DECL.match(first) or d.name.split(".")[-1].startswith("_aux_"):
                m = SYNTAX_DECL.match(first)
                if m and not m.group(1) and not is_local_rules(body):
                    syntax.append((start, body))
                continue
            chunks.append(Chunk(d.name, module, start, end))
        # global syntax the .ilean records no declaration for (`macro "name" : tactic => …`)
        ln = 0
        while ln < len(src.lines):
            l = src.lines[ln]
            off = src.starts[ln]
            m = SYNTAX_DECL.match(l)
            if m and not l[:1].isspace() and not m.group(1) and \
                    not any(a <= off < b for a, b in covered):
                j = ln + 1
                while j < len(src.lines) and src.lines[j][:1] in (" ", "\t", "|") and \
                        src.lines[j].strip():
                    j += 1
                block = "\n".join(src.lines[ln:j])
                if all(block != b for _, b in syntax) and not is_local_rules(block):
                    syntax.append((off, block))
                covered.append((off, src.starts[j]))
                ln = j
                continue
            ln += 1
        covered.sort()
        return chunks, syntax, covered

    def stray_commands(self, src: Src, covered) -> list[tuple[int, str]]:
        """Top-level commands outside declarations, other than scope and context commands."""
        out = []
        cov = sorted(covered)
        i = 0
        depth = 0
        for ln, l in enumerate(src.lines):
            off = src.starts[ln]
            opened = depth
            depth += l.count("/-") - l.count("-/")
            if opened > 0 or l.startswith("/-"):
                continue
            while i < len(cov) and cov[i][1] <= off:
                i += 1
            if i < len(cov) and cov[i][0] <= off < cov[i][1]:
                continue
            if not l or l[0] in " \t)]}|" or l.startswith(("--", "/-", "-/", "module", "public import",
                                                          "import", "namespace", "end", "section",
                                                          "noncomputable section", "@[expose]",
                                                          "public section", "open ", "variable",
                                                          "set_option", "local ", "macro_rules",
                                                          "universe", "attribute [local")):
                continue
            out.append((ln, l))
        return out

    # contexts ---------------------------------------------------------------------

    def dead_namespaces(self) -> set[str]:
        """Namespaces no declaration has afterwards (an `open` of one is dropped).  A
        declaration that keeps its name (`_root_.X.y`) keeps its namespace alive."""
        live = set()
        # moved declarations that keep their names are written in full where they are used,
        # so they do not keep a namespace alive
        finals = [p.name for p in self.place.values() if p.kind not in ("drop", "helper-fixed")]
        finals += [n for n, d in self.decls.items()
                   if d.module not in self.moving and not private_old(n)]
        for name in finals:
            parts = name.split(".")[:-1]
            for i in range(1, len(parts) + 1):
                live.add(".".join(parts[:i]))
        return {ns for ns in self.all_namespaces if ns not in live}

    def fix_open(self, line: str, dead: set[str], old_ns: str) -> str | None:
        m = re.match(r"^(\s*open\s+)(.*?)(\s+in)?\s*$", line, re.S)
        if not m:
            return line
        head, body, tail = m.group(1), m.group(2), m.group(3) or ""
        if "(" in body or "hiding" in body or "renaming" in body or "→" in body:
            ns = body.split()[0]
            full = self.resolve_ns(ns, old_ns)
            if full in dead:
                return None
            pm = re.fullmatch(r"(\S+)\s*\(([^()]*)\)", body.strip())
            if pm:
                # explicit names: the moved ones are written by their new names where used
                names = [x for x in pm.group(2).split() if f"{full}.{x}" not in self.place]
                if not names:
                    return None
                return f"{head}{pm.group(1)} ({' '.join(names)}){tail}"
            return line
        kept = [t for t in body.split() if self.resolve_ns(t, old_ns) not in dead]
        if not kept:
            return None
        return head + " ".join(kept) + tail

    def resolve_ns(self, ns: str, old_ns: str) -> str:
        ns = ns.removeprefix("_root_.")
        parts = old_ns.split(".") if old_ns else []
        for i in range(len(parts), -1, -1):
            cand = ".".join(parts[:i] + [ns]) if i else ns
            if cand in self.all_namespaces:
                return cand
        return ns

    def context_for(self, src: Src, line: int, dead: set[str], target: str = "") -> tuple:
        old_ns = scope_at(src, line)
        out = []
        local_names = self.short_names.get(src.module, {})
        blocks = list(context_at(src, line))
        simps = [self.place[n].name for n in LOCAL_SIMP.get(src.module, ())
                 if self.place[n].kind != "drop"]
        if simps and not target.startswith("OSR.Toolkit.LocalSimp."):
            self.context_needs |= set(simps)
            out.append("attribute [local simp] " + " ".join("_root_." + x for x in simps))
        for block in blocks:
            if block.lstrip().startswith("open"):
                fixed = self.fix_open(block, dead, old_ns)
                if fixed:
                    out.append(fixed)
                continue
            if block.lstrip().startswith("variable"):
                out.append(block)
                continue
            # local macros: rename the moved declarations they name, textually
            def sub(m):
                w = m.group(0)
                new = local_names.get(w)
                if new is None and "." in w:
                    parts = old_ns.split(".") if old_ns else []
                    for i in range(len(parts), -1, -1):
                        cand = ".".join(parts[:i] + [w]) if i else w
                        if cand in self.vis_to_new:
                            new = self.vis_to_new[cand]
                            break
                if new:
                    self.context_needs.add(new)
                    return "_root_." + new
                # a declaration that stays, reached through the old namespace: written in full,
                # since the macro is now defined in another namespace
                parts = old_ns.split(".") if old_ns else []
                for i in range(len(parts), 0, -1):
                    cand = ".".join(parts[:i] + [w])
                    if cand in self.staying_names:
                        return "_root_." + cand
                return w
            out.append(re.sub(r"(?<![\w.])[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*(?![\w])", sub, block))
        return tuple(out)

    # the run --------------------------------------------------------------------------

    def prepare(self):
        self.context_needs = set()
        self.staying_names = {n for n, d in self.decls.items()
                              if d.module not in self.moving and n not in self.place
                              and not private_old(n)}
        # structures and their fields, read from the sources (`structure S … where` and the
        # indented `field : …` lines after it)
        struct_fields: dict[str, set[str]] = collections.defaultdict(set)
        for src in self.sources.values():
            cur = None
            for line in src.lines:
                m = re.match(r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|public\s+)*"
                             r"(?:structure|class)\s+([\w']+)", line)
                if m:
                    cur = m.group(1)
                    continue
                if cur and line and not line[0].isspace() and not line.startswith("--"):
                    cur = None
                if cur:
                    for f in re.findall(r"^\s+([\w']+)\s*:(?!=)", line):
                        struct_fields[cur].add(f)
        structs = {n for n in self.decls if n.rsplit(".", 1)[-1] in struct_fields}
        self.fields = {n for n in self.decls if n.rsplit(".", 1)[0] in structs
                       and n.rsplit(".", 1)[1] in struct_fields[n.rsplit(".", 2)[-2]]}
        self.field_short = {n.rsplit(".", 1)[1] for n in self.fields}
        self.by_module = collections.defaultdict(list)
        for d in self.decls.values():
            self.by_module[d.module].append(d)
        self.all_namespaces = set()
        for n in self.decls:
            vis = n.split(".0.", 1)[1] if private_old(n) else n
            parts = vis.split(".")[:-1]
            for i in range(1, len(parts) + 1):
                self.all_namespaces.add(".".join(parts[:i]))
        self.vis_to_new = {}
        self.new_to_module = {}
        for n, p in self.place.items():
            if p.kind != "drop" and n in self.decls:
                vis = n.split(".0.", 1)[1] if private_old(n) else n
                self.vis_to_new[vis] = p.name
                self.new_to_module[p.name] = p.module
        self.short_names = collections.defaultdict(dict)
        for n, p in self.place.items():
            if p.kind == "drop" or n not in self.decls:
                continue
            vis = n.split(".0.", 1)[1] if private_old(n) else n
            self.short_names[self.decls[n].module][vis.rsplit(".", 1)[-1]] = p.name

    def run(self):
        self.prepare()
        dead = self.dead_namespaces()
        new_modules: dict[str, list[Chunk]] = collections.defaultdict(list)
        syntax_modules: dict[str, str] = {}
        self.syntax_of: dict[str, str] = {}
        for module in sorted(self.moving):
            if module not in self.sources:
                self.notes.append(f"no source for {module}")
                continue
            src = self.sources[module]
            chunks, syntax, covered = self.chunks_of(module)
            if syntax:
                sm = "OSR.Toolkit.Syntax." + module.split(".")[-1]
                self.syntax_of[module] = sm
                syntax.sort()
                line_last = src.text.count("\n", 0, syntax[-1][0])
                opens = [c for c in self.context_for(src, line_last, dead)
                         if c.lstrip().startswith("open")]
                # the syntax keeps its old namespace: its kind names (`…tacticSampleDomain`)
                # must not clash with another module's copy
                syntax_ns = scope_at(src, line_last) or "OSR.Toolkit"
                syntax_modules[sm] = (module, syntax_ns, "\n".join(opens) + "\n\n" +
                                      "\n\n".join(b for _, b in syntax))
            for ln, l in self.stray_commands(src, covered):
                self.report["stray top-level command dropped"] += 1
                self.notes.append(f"{module}:{ln + 1}: {l[:100]}")
            for c in chunks:
                p = self.place.get(c.name)
                if p is None or p.kind == "drop":
                    self.report["declarations dropped (catalogue lists)"] += 1
                    continue
                d = self.decls[c.name]
                c.target = p.module
                new_ns = namespace_of(p.module)
                line0 = src.text.count("\n", 0, c.start)
                old_ns = scope_at(src, line0)
                ns_cache = {}

                def old_ns_of(line, _src=src, _cache=ns_cache):
                    if line not in _cache:
                        _cache[line] = scope_at(_src, line)
                    return _cache[line]

                edits = self.ref_edits(src, c.start, c.end, lambda _l: old_ns, new_ns)
                # the declaration's own name
                s = src.off(d.selection[0], d.selection[1])
                e = src.off(d.selection[2], d.selection[3])
                if p.kind == "helper-fixed":
                    own = "_root_." + p.name
                else:
                    own = rel(p.name, new_ns) if p.name.startswith(new_ns + ".") \
                        else "_root_." + p.name
                edits = [x for x in edits if not (x[0] >= s and x[1] <= e)]
                edits.append((s, e, own))
                text = edit(src.text[c.start:c.end], edits, c.start)
                text = re.sub(r"(^|\n)((?:@\[[^\]\n]*\]\s*)?)private\s+", r"\1\2", text, count=1)
                text = re.sub(r"^((?:[^\n]*\n)*?\s*(?:@\[[^\]\n]*\]\s*)?)private\s+(def|theorem|lemma|"
                              r"abbrev|noncomputable|instance|structure|inductive)", r"\1\2", text, count=1)
                if c.name in LOCAL_SIMP.get(module, ()):
                    text = re.sub(r"@\[local simp\]\s*", "", text, count=1)
                c.text = text
                self.context_needs = set()
                c.context = self.context_for(src, line0, dead, p.module)
                c.need_names = {x: self.new_to_module[x] for x in self.context_needs
                                if x in self.new_to_module}
                c.needs = set(c.need_names.values()) - {p.module}
                c.order = (module, c.start)
                new_modules[p.module].append(c)
        self.new_modules = new_modules
        self.syntax_modules = syntax_modules
        self.prune_context_needs()
        return new_modules

    def prune_context_needs(self):
        """A name an `attribute [local …]` line of a moved section names may live in a module
        that imports the section's new module; that name is dropped from the line (reported)."""
        g = collections.defaultdict(set)
        for n, p in self.place.items():
            if p.kind == "drop" or n not in self.decls:
                continue
            for u in self.decls[n].uses:
                q = self.place.get(u)
                if q and q.kind != "drop" and q.module != p.module:
                    g[p.module].add(q.module)

        def reaches(a, b):
            seen, work = {a}, [a]
            while work:
                x = work.pop()
                if x == b:
                    return True
                for y in g.get(x, ()):
                    if y not in seen:
                        seen.add(y)
                        work.append(y)
            return False

        for mod, chunks in self.new_modules.items():
            for c in chunks:
                bad = [x for x, m in c.need_names.items() if m != mod and reaches(m, mod)]
                for x, m in c.need_names.items():
                    if x not in bad and m != mod:
                        g[mod].add(m)
                if not bad:
                    continue
                ctx = []
                for block in c.context:
                    if block.lstrip().startswith("attribute"):
                        for x in bad:
                            block = re.sub(r"\s*_root_\." + re.escape(x) + r"(?![\w.'])", "", block)
                        if not re.search(r"\]\s*\S", block):
                            continue
                    ctx.append(block)
                c.context = tuple(ctx)
                c.needs = {m for x, m in c.need_names.items() if x not in bad and m != mod}
                self.report["attribute names dropped (would make an import cycle)"] += len(bad)

    # modules ---------------------------------------------------------------------

    def old_imports(self, module: str) -> list[str]:
        src = self.sources[module]
        return re.findall(r"^(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)", src.text, re.M)

    def safe_core(self) -> set[str]:
        """Modules that stay and import nothing that moves (transitively)."""
        if hasattr(self, "_safe"):
            return self._safe
        bad = set(self.moving)
        imports = {m: self.old_imports(m) for m in self.sources}
        changed = True
        while changed:
            changed = False
            for m, ims in imports.items():
                if m not in bad and any(i in bad for i in ims):
                    bad.add(m)
                    changed = True
        self._safe = {m for m in self.sources if m not in bad}
        self._unsafe_staying = {m for m in bad if m not in self.moving}
        return self._safe

    def imports_for(self, module: str, chunks: list[Chunk]) -> list[str]:
        safe = self.safe_core()
        out = set()
        for n in self.members.get(module, ()):
            for u in self.decls[n].uses:
                m = self.new_module(u)
                if m and m != module:
                    out.add(m)
        for old in {c.module for c in chunks}:
            out |= self.frontier(old)
        for c in chunks:
            out |= c.needs
        if not fixed_place(module):
            out.add(MATHLIB_MODULE)
        out.discard(module)
        return sorted(out)

    def frontier(self, module: str) -> set[str]:
        """What a module's code could see that stays importable: its imports that stay (not
        importing anything that moves), through the ones that move, and the global syntax
        modules made from every moving module it saw."""
        cache = self.__dict__.setdefault("_frontier", {})
        if module in cache:
            return cache[module]
        cache[module] = set()
        safe = self.safe_core()
        out = set()
        if module in self.syntax_of:
            out.add(self.syntax_of[module])
        for i in self.old_imports(module):
            if not i.startswith("OSR") or i in safe:
                out.add(i)
            elif i in self.sources:
                out |= self.frontier(i)
        cache[module] = out
        return out

    def order_chunks(self, module: str, chunks: list[Chunk]) -> list[Chunk]:
        by = {c.name: c for c in chunks}
        deps = {c.name: {u for u in self.decls[c.name].uses if u in by and u != c.name}
                for c in chunks}
        # nested declarations count for their parents
        nested_parent = {}
        for n, p in self.place.items():
            if p.module == module and n not in by:
                for c in chunks:
                    if n.startswith(c.name + ".") or (private_old(n) and False):
                        nested_parent[n] = c.name
        for c in chunks:
            extra = set()
            for u in self.decls[c.name].uses:
                if u in nested_parent and nested_parent[u] != c.name:
                    extra.add(nested_parent[u])
            deps[c.name] |= extra
        done, out = set(), []
        for c in sorted(chunks, key=lambda c: c.order):
            stack = [c.name]
            while stack:
                n = stack[-1]
                if n in done:
                    stack.pop()
                    continue
                pend = sorted((d for d in deps[n] if d not in done and d not in stack),
                              key=lambda d: by[d].order)
                if pend:
                    stack.append(pend[0])
                else:
                    done.add(n)
                    out.append(by[n])
                    stack.pop()
        return out

    def render(self, module: str, chunks: list[Chunk]) -> str:
        ns = namespace_of(module)
        kind = module.rsplit(".", 1)[-1]
        sec = section_of(module)
        title = {"Stated": "statements", "Lemmas": "lemmas"}.get(kind, "proofs")
        head = [f"module", ""]
        for i in self.imports_for(module, chunks):
            head.append(f"public import {i}")
        head += ["", "@[expose] public section", "noncomputable section", ""]
        if sec:
            head.append(f"/-! # Rubi section {sec[1:].replace('_', '.')}: {title} "
                        f"(core v2 layout, docs/core-v2.md) -/")
            head.append("")
        head.append(f"namespace {ns}")
        head.append("")
        body = []
        prev = None
        for c in self.order_chunks(module, chunks):
            key = (c.module, c.context)
            if key != prev:
                if prev is not None:
                    body.append("end\n")
                body.append("section")
                body.extend(c.context)
                body.append("")
                prev = key
            body.append(c.text.strip("\n") + "\n")
        if prev is not None:
            body.append("end\n")
        return "\n".join(head + body + [f"end {ns}", ""])

    def finish(self):
        self.members = collections.defaultdict(set)
        for n, p in self.place.items():
            if p.kind != "drop" and n in self.decls:
                self.members[p.module].add(n)

    def rewrite_staying(self) -> dict[str, str]:
        """New text of every staying module that refers to something that moved."""
        out = {}
        for m, src in self.sources.items():
            if m in self.moving:
                continue
            touched = [u for u in self.usages.get(m, ()) if u.target in self.place]
            ims = self.old_imports(m)
            if not touched and not any(i in self.moving for i in ims):
                continue
            gone = sorted({u.target for u in touched if self.place[u.target].kind == "drop"
                           and not u.target.split(".")[-1].startswith("_")})
            if gone and m.startswith("OSRTest."):
                # a test of the catalogue lists, which core v2 removes: removed with them
                self.notes.append(f"test removed {m}: uses {' '.join(gone[:5])}")
                self.report["tests removed (they test catalogue lists)"] += 1
                out[m] = None
                continue
            if gone:
                self.notes.append(f"staying {m} uses dropped {' '.join(gone[:5])}")
            cache = {}

            def ns_of(line, _src=src, _c=cache):
                if line not in _c:
                    _c[line] = scope_at(_src, line)
                return _c[line]

            edits = self.ref_edits(src, 0, len(src.text) + 1, ns_of, None)
            text = edit(src.text, edits, 0)
            # imports: an import of a moved module becomes the new modules it was used for
            needed = set()
            for d in self.by_module.get(m, ()):
                    for u in d.uses:
                        nm = self.new_module(u)
                        if nm and nm != m and u in self.place:
                            needed.add(nm)
            # what the module itself names (a test's `#check`, `#guard`, …), and what the
            # moved imports brought with them that stays
            for u in touched:
                nm = self.new_module(u.target)
                if nm and nm != m:
                    needed.add(nm)
            for i in ims:
                if i in self.moving:
                    needed |= {x for x in self.frontier(i) if x != m}
            dead = self.__dict__.setdefault("_dead", self.dead_namespaces())
            fixed_lines = []
            for k, l in enumerate(text.split("\n")):
                if re.match(r"^\s*open\s", l):
                    l2 = self.fix_open(l, dead, ns_of(k))
                    if l2 is None:
                        continue
                    l = l2
                fixed_lines.append(l)
            text = "\n".join(fixed_lines)
            lines = text.split("\n")
            new_lines, seen = [], set()
            inserted = False
            for l in lines:
                mm = re.match(r"^((?:public\s+)?(?:meta\s+)?import)\s+([\w.]+)\s*$", l)
                if mm and mm.group(2) in self.moving:
                    if not inserted:
                        for nm in sorted(needed):
                            if nm not in seen:
                                new_lines.append(f"{mm.group(1)} {nm}")
                                seen.add(nm)
                        inserted = True
                    continue
                if mm:
                    seen.add(mm.group(2))
                new_lines.append(l)
            if inserted and MATHLIB_MODULE not in seen:
                # the moved modules brought Mathlib with them
                idx = max((i for i, l in enumerate(new_lines)
                           if re.match(r"^(public\s+)?(meta\s+)?import|^module\s*$", l)), default=-1)
                new_lines.insert(idx + 1, f"public import {MATHLIB_MODULE}")
                seen.add(MATHLIB_MODULE)
            if not inserted and needed - seen:
                # insert after the last import
                idx = max(i for i, l in enumerate(new_lines) if re.match(r"^(public\s+)?import", l))
                for nm in sorted(needed - seen):
                    new_lines.insert(idx + 1, f"public import {nm}")
            out[m] = "\n".join(new_lines)
        return out

    def module_graph(self, rendered: dict[str, str]) -> dict[str, set[str]]:
        g = {}
        for m, text in rendered.items():
            g[m] = set(re.findall(r"^(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)", text, re.M))
        return g


def cycles(g: dict[str, set[str]]) -> list[list[str]]:
    index, low, on, stack, out = {}, {}, set(), [], []
    counter = [0]
    sys.setrecursionlimit(100000)

    def strong(v):
        index[v] = low[v] = counter[0]
        counter[0] += 1
        stack.append(v)
        on.add(v)
        for w in g.get(v, ()):
            if w not in g:
                continue
            if w not in index:
                strong(w)
                low[v] = min(low[v], low[w])
            elif w in on:
                low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            comp = []
            while True:
                w = stack.pop()
                on.discard(w)
                comp.append(w)
                if w == v:
                    break
            if len(comp) > 1:
                out.append(comp)

    for v in g:
        if v not in index:
            strong(v)
    return out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--ilean", type=Path, default=ILEAN)
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args()
    t = Transformer(args.ilean)
    new_modules = t.run()
    t.finish()
    rendered = {m: t.render(m, cs) for m, cs in new_modules.items()}
    for sm, (old, syntax_ns, text) in t.syntax_modules.items():
        ims = sorted(i for i in t.frontier(old) if i != sm)
        rendered[sm] = "module\n\n" + "".join(f"public import {i}\n" for i in ims) + \
            f"\n@[expose] public section\n\nnamespace {syntax_ns}\n\n" + text + f"\n\nend {syntax_ns}\n"
    rendered[MATHLIB_MODULE] = (
        "module\n\n" + "".join(f"public import {m}\n" for m in (
            Path(__file__).with_name("mathlib-imports.txt").read_text().split())) +
        "\n/-! The Mathlib modules proofs and lemmas import (see scripts/rename_v2/apply.py). -/\n")
    staying = t.rewrite_staying()
    g = t.module_graph({**rendered, **{m: x for m, x in staying.items() if x is not None}})
    cyc = cycles(g)
    print(f"new modules: {len(rendered)}; staying modules rewritten: {len(staying)}; "
          f"moving modules removed: {len(t.moving)}; import cycles: {len(cyc)}")
    for k, v in sorted(t.report.items()):
        print(f"  {k}: {v}")
    for c in cyc[:10]:
        print("  cycle: " + " ".join(sorted(c)[:8]) + (" …" if len(c) > 8 else ""), len(c))
    for c in cyc:
        cs = set(c)
        for m in sorted(cs)[:3]:
            for n in t.members.get(m, ()):
                for u in t.decls[n].uses:
                    um = t.new_module(u)
                    if um in cs and um != m:
                        t.notes.append(f"cycle edge {m} -> {um}: {n} uses {u}")
                        break
    with (ROOT / "data" / "rename-v2-placement.tsv").open("w") as f:
        f.write("# Generated by scripts/rename_v2/apply.py: old name, new name, new module, kind, "
                "old module (read by port_branch.py).\n")
        for n, p in sorted(t.place.items()):
            if n in t.decls:
                f.write(f"{n}\t{p.name}\t{p.module}\t{p.kind}\t{t.decls[n].module}\n")
    notes = ROOT / ".lake" / "rename-v2-notes.txt"
    notes.write_text("\n".join(t.notes) + "\n")
    if args.dry_run:
        return 0 if not cyc else 1
    for m in t.moving:
        p = module_path(m)
        if p.exists() and m not in rendered:
            p.unlink()
    for m, text in {**rendered, **staying}.items():
        p = module_path(m)
        if text is None:
            if p.exists():
                p.unlink()
            continue
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
