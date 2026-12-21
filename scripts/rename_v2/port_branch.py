#!/usr/bin/env python3
"""Port a branch written against the old layout onto the core v2 layout.

    python3 scripts/rename_v2/port_branch.py REF [--base COMMIT] [--dry-run]

For every Lean file under `OSR/` that REF changes (against its merge base with the old tree,
`--base`, default the commit `data/rename-v2-placement.tsv` was made from), the declarations the
branch adds or changes are carried over:

* a declaration the placement knows (a renamed catalogue theorem, a moved helper) replaces the
  declaration at its new name in its new module;
* a new catalogue theorem (`<old rule>_real`, `…_holdsF_complex`, `…_counterexample_real`)
  goes to its rule's proofs module under its v2 name (`data/rename-v2.tsv`);
* any other new declaration goes to the module of the ported declarations that use it, or,
  failing that, to `OSR/Rubi/C<n>/S<sec>/Lemmas/Ported.lean` of the section.

References are renamed textually: an identifier is resolved as Lean would (the current
namespace and its parents, then the file's `open`s) against the old names in the placement,
and rewritten to the shortest name that resolves at its new place.  Catalogue lists
(`entries…`, `catalogPart…`) are skipped: proofs are found by name.  Files outside `OSR/`
(the justfile, scripts) are left for the porter to merge by hand and are listed.

The working tree must be the v2 tree (after `apply.py`).  Nothing is committed or pushed.
"""
from __future__ import annotations

import argparse
import collections
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from apply import (CATALOGUE_NAME, ROOT, module_path, namespace_of, rel,  # noqa: E402
                   section_of)

IDENT = re.compile(r"(?<![\w.'])(?:_root_\.)?[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*")
DECL_HEAD = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|"
                       r"unsafe|nonrec)\s+)*(theorem|lemma|def|abbrev|instance|structure|"
                       r"inductive|opaque)\s+([^\s:({\[]+)", re.M)
TOP = re.compile(r"^(?:@\[|/--|set_option\s.*\sin$|open\s.*\sin$|omit\s.*\sin$|"
                 r"(?:private|protected|noncomputable|partial|unsafe|nonrec)\s|theorem\s|lemma\s|"
                 r"def\s|abbrev\s|instance\b|structure\s|inductive\s|example\b|namespace\s|end\b|"
                 r"section\b|open\s|variable\b|local\s|macro|syntax|attribute\s|#|"
                 r"@\[expose\]|public\s|module\b|import\s)")


def git(*args: str) -> str:
    return subprocess.run(["git", *args], cwd=ROOT, check=True, capture_output=True,
                          text=True).stdout


def load_placement():
    place, old_ns = {}, set()
    for line in (ROOT / "data" / "rename-v2-placement.tsv").read_text().splitlines():
        if line.startswith("#"):
            continue
        old, new, module, kind, old_module = line.split("\t")
        vis = old.split(".0.", 1)[1] if old.startswith("_private.") else old
        place[vis] = (new, module, kind, old_module)
    renames = {}
    for line in (ROOT / "data" / "rename-v2.tsv").read_text().splitlines():
        if not line.startswith("#"):
            old, new, _, newmod, kind = line.split("\t")
            renames[old] = (new, newmod, kind)
    return place, renames


def commands(text: str):
    """Top-level commands: (kind, namespace, opens, text, declared name or None)."""
    lines = text.split("\n")
    out, ns, opens, cur = [], [], [], []
    depth = 0

    def flush():
        if cur:
            block = "\n".join(cur).rstrip()
            m = DECL_HEAD.search(block)
            name = m.group(2) if m else None
            out.append((".".join(ns), tuple(opens), block, name))
            cur.clear()

    for l in lines:
        start_comment = depth == 0
        depth += l.count("/-") - l.count("-/")
        if not start_comment or not l or l[0].isspace() or not TOP.match(l):
            if cur:
                cur.append(l)
            continue
        # a new top-level command; attribute / doc / `… in` prefixes stay with what follows
        if cur and re.match(r"^(@\[[^\]]*\]\s*$|/--|set_option\s.*\sin$|open\s.*\sin$|omit\s.*\sin$)", cur[0]) \
                and DECL_HEAD.search("\n".join(cur)) is None:
            cur.append(l)
            continue
        flush()
        m = re.match(r"^namespace\s+([\w.]+)", l)
        if m:
            ns.append(m.group(1))
            continue
        if re.match(r"^end\s+([\w.]+)", l) and ns:
            ns.pop()
            continue
        m = re.match(r"^open\s+(.*?)\s*$", l)
        if m and not l.rstrip().endswith(" in"):
            body = m.group(1)
            em = re.match(r"([\w.]+)\s*\(([^)]*)\)", body)
            if em:
                # `open X (a b)`: aliases, kept as `=X.a`
                opens.extend("=" + em.group(1) + "." + a for a in em.group(2).split())
            else:
                opens.extend(t for t in body.split() if not t.startswith("("))
            continue
        cur.append(l)
    flush()
    return [c for c in out if c[3]]


def resolve(ident: str, ns: str, opens, place) -> str | None:
    ident = ident.removeprefix("_root_.")
    parts = ns.split(".") if ns else []
    for i in range(len(parts), -1, -1):
        cand = ".".join(parts[:i] + [ident]) if i else ident
        if cand in place:
            return cand
    for o in opens:
        if o.startswith("="):
            target = o[1:]
            if target.rsplit(".", 1)[-1] == ident.split(".")[0]:
                rest = ident[len(ident.split(".")[0]):]
                for i in range(len(parts), -1, -1):
                    cand = (".".join(parts[:i] + [target]) if i else target) + rest
                    if cand in place:
                        return cand
            continue
        for i in range(len(parts), -1, -1):
            full_o = ".".join(parts[:i] + [o]) if i else o
            if full_o + "." + ident in place:
                return full_o + "." + ident
    return None


USED: set[str] = set()


def rewrite(text: str, ns: str, opens, place, new_ns: str, extra: dict[str, str]) -> str:
    def sub(m):
        t = m.group(0)
        full = resolve(t, ns, opens, place)
        if full is None:
            # a dotted name: try its head (`r1111c9.conditions`)
            head, _, rest = t.partition(".")
            fh = resolve(head, ns, opens, place) if rest else None
            if fh:
                USED.add(place[fh][1])
                return rel(place[fh][0], new_ns) + "." + rest
            q = ns + "." + t if ns else t
            if q in extra:
                USED.add("ported:" + extra[q])
                return rel(extra[q], new_ns)
            return t
        USED.add(place[full][1])
        return rel(place[full][0], new_ns)
    return IDENT.sub(sub, text)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("ref")
    ap.add_argument("--base")
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args()
    place, renames = load_placement()
    base = args.base or git("merge-base", args.ref, "HEAD").strip()
    changed = git("diff", "--name-only", base, args.ref).split()
    ported = collections.defaultdict(list)   # new module -> [(new full name, text, replace)]
    report = collections.Counter()
    by_hand = []
    for path in changed:
        if not (path.startswith("OSR/") and path.endswith(".lean")):
            by_hand.append(path)
            continue
        try:
            old_text = git("show", f"{base}:{path}")
        except subprocess.CalledProcessError:
            old_text = ""
        new_text = git("show", f"{args.ref}:{path}")
        before = {(c[0] + "." + c[3]).lstrip("."): c[2] for c in commands(old_text)}
        module = path[:-5].replace("/", ".")
        file_imports = {i for i in re.findall(r"^(?:public\s+)?import\s+([\w.]+)", new_text, re.M)
                        if module_path(i).exists() or not i.startswith("OSR")}
        cmds = commands(new_text)
        todo = []
        for ns, opens, text, name in cmds:
            full = (ns + "." + name).lstrip(".") if not name.startswith("_root_.") \
                else name.removeprefix("_root_.")
            if before.get(full) == text:
                continue
            if CATALOGUE_NAME.search("." + full.rsplit(".", 1)[-1]):
                report["catalogue lists skipped"] += 1
                continue
            todo.append((ns, opens, text, name, full))
        # where each goes
        extra: dict[str, str] = {}
        target: dict[str, tuple[str, str, bool]] = {}
        for ns, opens, text, name, full in todo:
            if full in place:
                new, mod, _, _ = place[full]
                target[full] = (new, mod, True)
            elif full in renames:
                new, mod, _ = renames[full]
                target[full] = (new, mod, False)
            else:
                m = re.match(r"(.*?)(_holdsF)?(_counterexample)?_(real|complex)$", name)
                rfull = m and resolve(m.group(1), ns, opens, place)
                rule = rfull and place.get(rfull)
                if rule:
                    new = rule[0] + ("_fractional" if m.group(2) else "") + \
                        ("_counterexample" if m.group(3) else "") + "_" + m.group(4)
                    from_layout = proofs_module_of(rule[0])
                    target[full] = (new, from_layout or rule[1], False)
        for ns, opens, text, name, full in todo:
            if full in target:
                continue
            users = {target[f][1] for (_, _, t2, _, f) in todo
                     if f in target and re.search(r"(?<![\w.])" + re.escape(name) + r"(?![\w'])", t2)}
            if len(users) == 1:
                mod = users.pop()
            else:
                sec = next((section_of(target[f][1]) for f in target if section_of(target[f][1])), None)
                ch = next((target[f][1].split(".")[2] for f in target if section_of(target[f][1])), None)
                mod = f"OSR.Rubi.{ch}.{sec}.Lemmas.Ported" if sec else "OSR.Toolkit.Ported"
            target[full] = (namespace_of(mod) + "." + name.removeprefix("_root_."), mod, False)
        for full, (new, mod, _) in target.items():
            extra[full] = new
        for ns, opens, text, name, full in todo:
            new, mod, replace = target[full]
            new_ns = namespace_of(mod)
            USED.clear()
            body = rewrite(text, ns, opens, place, new_ns, extra)
            needs = set()
            for u in USED:
                if u.startswith("ported:"):
                    t = next((v for v in target.values() if v[0] == u[7:]), None)
                    if t:
                        needs.add(t[1])
                else:
                    needs.add(u)
            needs |= file_imports
            needs.discard(mod)
            short_new = rel(new, new_ns)
            body = DECL_HEAD.sub(lambda m: m.group(0)[:m.start(2) - m.start(0)] + short_new, body, 1)
            body = re.sub(r"(^|\n)((?:@\[[^\]\n]*\]\s*)?)private\s+", r"\1\2", body, count=1)
            kept = [o for o in opens if not o.startswith("=") and resolve_ns_alive(o, place)]
            ported[mod].append((new, body, kept, needs))
            report["declarations ported"] += 1
    for mod, items in sorted(ported.items()):
        print(f"{mod}: {len(items)}")
        for new, *_ in items[:6]:
            print(f"    {new}")
    for k, v in report.items():
        print(f"{k}: {v}")
    if by_hand:
        print("merge by hand: " + " ".join(by_hand))
    if args.dry_run:
        return 0
    for mod, items in ported.items():
        write_into(mod, items)
    return 0


def resolve_ns_alive(o: str, place) -> bool:
    """An `open` stays unless every declaration of the namespace moved."""
    prefix = o + "."
    moved = any(k.startswith(prefix) for k in place)
    return not moved


_layout = None


def proofs_module_of(rule_name: str) -> str | None:
    global _layout
    if _layout is None:
        _layout = {}
        for line in (ROOT / "data" / "layout-v2.tsv").read_text().splitlines():
            if not line.startswith(("#", "id\t")):
                c = line.split("\t")
                _layout[c[4]] = c[3]
    return _layout.get(rule_name)


def write_into(mod: str, items) -> None:
    path = module_path(mod)
    ns = namespace_of(mod)
    if path.exists():
        text = path.read_text()
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        text = (f"module\n\npublic import OSR.Calculus\n\n@[expose] public section\n"
                f"noncomputable section\n\nnamespace {ns}\n\nend {ns}\n")
    imports = set()
    for new, body, opens, needs in items:
        imports |= needs
        short_new = rel(new, ns)
        m = re.search(r"^(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|protected|nonrec)\s+)*"
                      r"(?:theorem|lemma|def|abbrev)\s+" + re.escape(short_new) + r"\b", text, re.M)
        if m:
            end = re.search(r"\n(?=\S)", text[m.end():])
            stop = m.end() + (end.start() if end else len(text) - m.end())
            text = text[:m.start()] + body + text[stop:]
        else:
            block = "section\n" + (f"open {' '.join(opens)}\n" if opens else "") + "\n" + body + \
                "\n\nend\n\n"
            idx = text.rfind(f"end {ns}")
            text = text[:idx] + block + text[idx:]
    have = set(re.findall(r"^(?:public\s+)?import\s+([\w.]+)", text, re.M))
    add = sorted(i for i in imports if i not in have and i != mod)
    if add:
        last = list(re.finditer(r"^(?:public\s+)?import\s+[\w.]+\s*$", text, re.M))[-1]
        text = text[:last.end()] + "".join(f"\npublic import {i}" for i in add) + text[last.end():]
    path.write_text(text)


if __name__ == "__main__":
    sys.exit(main())
