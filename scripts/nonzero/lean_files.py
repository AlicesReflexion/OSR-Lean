"""The top-level declarations of the Lean files, by full name, found by text."""
from __future__ import annotations

import collections
import pathlib
import re

START = re.compile(r"^(?:/--|/-!|/-|@\[|public |private |protected |noncomputable |theorem |lemma |def |abbrev |instance"
                   r"|structure |inductive |class |namespace |section|end\b|open |variable|universe |omit "
                   r"|set_option |attribute |local |import |module|mutual|example|--)", re.M)
NAME = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|unsafe) )*"
                  r"(theorem|lemma|def|abbrev) ([^\s:({\[]+)", re.M)
IDENT = re.compile(r"[A-Za-z_][\w'?!]*(?:\.[A-Za-z_][\w'?!]*)*")


class Block:
    """A declaration with its docstring and attributes, or any other top-level text."""

    def __init__(self, text: str, path: pathlib.Path):
        self.text, self.path = text, path
        self.kind = self.name = None       # "theorem", "def", …, and the full name
        self.scope: tuple = ()             # the namespaces around it, and the opened ones


def split(text: str, path: pathlib.Path) -> list[Block]:
    cuts = [m.start() for m in START.finditer(text)]
    # no cut inside a comment, and none between a docstring or attribute and its declaration
    comments = [(m.start(), m.end()) for m in re.finditer(r"/-.*?-/", text, re.S)]
    k, keep = 0, []
    for c in cuts:
        while k < len(comments) and comments[k][1] <= c:
            k += 1
        if k < len(comments) and comments[k][0] < c < comments[k][1]:
            continue
        keep.append(c)
    blocks, begin = [], 0
    for i, c in enumerate(keep):
        before = text[begin:c]
        if c == begin or re.fullmatch(
                r"\s*(?:/--(?:(?!-/).)*-/\s*|@\[[^\n]*\]\s*|omit [^\n]* in\s*|open [^\n]* in\s*"
                r"|set_option [^\n]* in\s*|variable [^\n]* in\s*|--[^\n]*\s*)+", before, re.S):
            continue
        blocks.append(Block(before, path))
        begin = c
    blocks.append(Block(text[begin:], path))
    stack: list = []
    opened: list = []
    for b in blocks:
        line = b.text.strip()
        if m := re.match(r"namespace (\S+)", line):
            stack.append((m[1], len(opened)))
        elif re.match(r"(?:@\[[^\]]*\]\s*)?(?:public |noncomputable )*section\b", line):
            stack.append((None, len(opened)))
        elif re.match(r"end\b", line):
            if stack:
                del opened[stack.pop()[1]:]
        elif re.match(r"open (?!.* in\s)", line) and " in\n" not in b.text:
            opened += re.findall(r"[A-Z][\w.]*", line.split("(")[0])
        ns = ".".join(n for n, _ in stack if n)
        b.scope = (ns, tuple(opened))
        body = re.sub(r"^\s*(?:/-.*?-/\s*|--[^\n]*\n\s*|(?:omit|open|set_option|variable) [^\n]* in\s*)*", "", b.text, flags=re.S)
        if m := NAME.match(body):
            b.kind = m[1]
            b.name = m[2][7:] if m[2].startswith("_root_.") else f"{ns}.{m[2]}" if ns else m[2]
    return blocks


class Library:
    def __init__(self, root: pathlib.Path):
        self.root = root
        self.files: dict[pathlib.Path, list[Block]] = {}
        self.by_name: dict[str, Block] = {}
        self.by_last = collections.defaultdict(list)
        for p in sorted((root / "OSR").rglob("*.lean")):
            text = p.read_text(encoding="utf-8")
            self.files[p] = split(text, p)
            assert "".join(b.text for b in self.files[p]) == text, p
            for b in self.files[p]:
                if b.name:
                    self.by_name[b.name] = b
                    self.by_last[b.name.split(".")[-1]].append(b)

    def module(self, p: pathlib.Path) -> str:
        return ".".join(p.relative_to(self.root).with_suffix("").parts)

    def path(self, module: str) -> pathlib.Path:
        return self.root / (module.replace(".", "/") + ".lean")

    def resolve(self, token: str, at: Block) -> Block | None:
        """The declaration a name means at a block, by its namespaces and the opened ones."""
        token = token.removeprefix("_root_.")
        ns, opened = at.scope
        parts = ns.split(".") if ns else []
        prefixes = [".".join(parts[:k]) for k in range(len(parts), -1, -1)]
        tries = [f"{q}.{token}" if q else token for q in prefixes]
        for o in opened:
            tries += [f"{q}.{o}.{token}" if q else f"{o}.{token}" for q in prefixes]
        for t in tries:
            if t in self.by_name:
                return self.by_name[t]
        return None

    def is_rule(self, b: Block | None) -> bool:
        return b is not None and b.kind in ("def", "abbrev") and bool(
            re.search(r"(?:def|abbrev) \S+\s*:\s*(?:OSR\.)?(?:Calculus\.)?CRule\b", b.text))

    def rules_in(self, b: Block) -> list[Block]:
        """The rule definitions that a definition is built from, through all steps."""
        out: dict[str, Block] = {}
        todo = [b]
        while todo:
            at = todo.pop()
            for token in dict.fromkeys(IDENT.findall(re.sub(r'"[^"]*"', "", at.text))):
                stem = token
                for field in (".conditions", ".id", ".body", ".result", ".integrals", ".substs"):
                    stem = stem.removesuffix(field)
                c = self.resolve(stem, at)
                if self.is_rule(c) and c is not b and c.name not in out:
                    out[c.name] = c
                    todo.append(c)
        return list(out.values())

    def unfold(self, b: Block) -> list[str]:
        """What `simp` needs to see the conditions of a rule: the rules it is built from and the
        named conditions and terms among them."""
        out = {c.name: c for c in [b, *self.rules_in(b)]}
        todo = [(c, c.text[m.end():]) for c in out.values()
                if (m := re.search(r"\bconditions\s*:=", c.text))]
        while todo:
            at, text = todo.pop()
            for token in dict.fromkeys(IDENT.findall(re.sub(r'"[^"]*"', "", text))):
                c = self.resolve(token, at)
                if c is not None and len(token) > 1 and c.name not in out and c.kind in ("def", "abbrev") and re.search(
                        r"(?:def|abbrev) [^:]*(?:\([^)]*\)\s*)*:\s*(?:List )?(?:OSR\.)?(?:Cond|Expr)\b", c.text):
                    out[c.name] = c
                    todo.append((c, c.text.split(":=", 1)[-1]))
        return list(out)
