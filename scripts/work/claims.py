#!/usr/bin/env python3
"""Claims of units of work, and the check that a pull request stays inside its claim.

    python3 scripts/work/claims.py check [--claims data/claims.tsv]
    python3 scripts/work/claims.py sync ISSUES.json PRS.json [--today YYYY-MM-DD] [--write]
    python3 scripts/work/claims.py scope AUTHOR CHANGES [--base REV] [--claims data/claims.tsv]

A unit of work is one proofs module of core v2's layout, named without its
`OSR.Rubi.` prefix: `C1.S1_1_1_2.Proofs2` is `OSR/Rubi/C1/S1_1_1_2/Proofs2.lean`.
`data/claims.tsv` records who holds which unit:

    unit	handle	claimed	issue
    C1.S1_1_1_2.Proofs2	someone	2027-01-04	123

**check** validates the file: known units (from the layout), one holder per
unit, and dates.

**sync** computes the claims from the open "claim" issues and the open pull
requests (JSON as written by `gh issue list --label claim --json
number,title,author,createdAt` and `gh pr list --json
number,author,title,body,isDraft,updatedAt,createdAt,files`). It never posts:
it prints the new claims file (or writes it with `--write`) and a list of
actions for a maintainer to take (accept, refuse, lapse). The rules:

- first come, first served: the earliest open claim issue for a unit wins;
- a person holds at most `LIMIT_NEW` unit until one of their pull requests has
  been merged here, and `LIMIT` units after that (`--merged HANDLE...`);
- a claim lapses if no pull request that names the unit is open
  `OPEN_PR_DAYS` days after the claim, or if its pull request has had no
  activity for `IDLE_DAYS` days.

**scope** reads a pull request's changes (`git diff --name-status BASE...HEAD`
output in the file CHANGES, or `-` for stdin) and checks that it edits only
proofs modules of units its author holds, and otherwise only adds new lemma
modules (`OSR/Rubi/C<n>/S<section>/Lemmas/<Name>.lean` in a section of a held
unit, or `OSR/Toolkit/<Name>.lean`). The one exception is a new variant of a rule
in a held unit: its row in `data/layout-v2.tsv` and its note in
`data/rule-notes.tsv` may be added (`variant_problems`; no existing line may
change). `--base REV` lets it read those two files; without it, a change to them
is out of scope. Exit status 0 when the change is in scope, 1 otherwise, with the
reasons.
"""

from __future__ import annotations

import argparse
import csv
import datetime as dt
import json
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import layout as layout_mod  # noqa: E402

ROOT = layout_mod.ROOT
CLAIMS = ROOT / "data" / "claims.tsv"
COLUMNS = ["unit", "handle", "claimed", "issue"]
COLUMNS_LAYOUT = layout_mod.COLUMNS
LIMIT_NEW, LIMIT = 1, 3
OPEN_PR_DAYS, IDLE_DAYS = 3, 14
UNIT_RE = re.compile(r"\b(?:OSR[./]Rubi[./])?(C\d+[./]S[0-9A-Za-z_]+[./]Proofs(?:\d+(?:_\d+)?)?)(?:\.lean)?\b")
HEADER = """\
# Claims of units of work (proofs modules of the core v2 layout), one per line, tab-separated.
# Written by scripts/work/claims.py sync from the open claim issues; see CONTRIBUTING.md.
"""


@dataclass
class Claim:
    unit: str
    handle: str
    claimed: dt.date
    issue: int | None = None


def normalize(unit: str) -> str:
    return unit.replace("/", ".").removeprefix("OSR.Rubi.").removesuffix(".lean")


def find_units(text: str) -> list[str]:
    return [normalize(m) for m in UNIT_RE.findall(text or "")]


def read(path: Path = CLAIMS) -> dict[str, Claim]:
    out: dict[str, Claim] = {}
    with path.open(newline="") as f:
        lines = [line for line in f if not line.startswith("#")]
    if not lines or lines[0].split("\t")[0].strip() != "unit":
        return out  # the pre-v2 file (claims of sections); nothing to read
    for r in csv.DictReader(lines, delimiter="\t"):
        c = Claim(normalize(r["unit"]), r["handle"], dt.date.fromisoformat(r["claimed"]),
                  int(r["issue"]) if r.get("issue") else None)
        if c.unit in out:
            raise SystemExit(f"{path}: unit {c.unit} claimed twice")
        out[c.unit] = c
    return out


def render(claims: dict[str, Claim]) -> str:
    rows = [HEADER + "\t".join(COLUMNS)]
    for c in sorted(claims.values(), key=lambda c: c.unit):
        rows.append(f"{c.unit}\t{c.handle}\t{c.claimed.isoformat()}\t{c.issue or ''}")
    return "\n".join(rows) + "\n"


def known_units() -> set[str] | None:
    status = ROOT / "site" / "data.json"
    if not layout_mod.LAYOUT.exists() and not status.exists():
        return None
    data = json.loads(status.read_text()) if status.exists() else {}
    return {p.unit for p in layout_mod.load(data).values()}


def cmd_check(args) -> int:
    claims = read(args.claims)
    units = known_units()
    bad = [c.unit for c in claims.values() if units is not None and c.unit not in units]
    for u in bad:
        print(f"unknown unit: {u}")
    print(f"{len(claims)} claims, {len(bad)} unknown units")
    return 1 if bad else 0


def date_of(stamp: str) -> dt.date:
    return dt.datetime.fromisoformat(stamp.replace("Z", "+00:00")).date()


def sync(claims: dict[str, Claim], issues: list[dict], prs: list[dict], today: dt.date,
         merged: set[str], units: set[str] | None) -> tuple[dict[str, Claim], list[str]]:
    actions: list[str] = []
    prs_by_unit: dict[str, list[dict]] = {}
    for pr in prs:
        text = " ".join([pr.get("title", ""), pr.get("body", "")] +
                        [f["path"] for f in pr.get("files", [])])
        for u in set(find_units(text)):
            prs_by_unit.setdefault(u, []).append(pr)
    out: dict[str, Claim] = {}
    ended: set[int] = set()  # claim issues of lapsed claims: to be closed, never re-accepted
    open_issue_numbers = {i["number"] for i in issues}
    # Existing claims: keep, or lapse.
    for c in claims.values():
        mine = [p for p in prs_by_unit.get(c.unit, []) if p["author"]["login"] == c.handle]
        if c.issue is not None and c.issue not in open_issue_numbers and not mine:
            actions.append(f"release {c.unit} ({c.handle}): claim issue #{c.issue} was closed")
            continue
        if not mine and (today - c.claimed).days > OPEN_PR_DAYS:
            ended.add(c.issue)
            actions.append(f"lapse {c.unit} ({c.handle}): no pull request {OPEN_PR_DAYS} days after the claim"
                           + (f"; close #{c.issue} with the lapse comment" if c.issue else ""))
            continue
        last = max((date_of(p["updatedAt"]) for p in mine), default=c.claimed)
        if (today - last).days > IDLE_DAYS:
            ended.add(c.issue)
            actions.append(f"lapse {c.unit} ({c.handle}): no activity for {(today - last).days} days"
                           + (f"; close #{c.issue} with the lapse comment" if c.issue else ""))
            continue
        out[c.unit] = c
    # New claim issues, earliest first.
    held: dict[str, int] = {}
    for c in out.values():
        held[c.handle] = held.get(c.handle, 0) + 1
    for issue in sorted(issues, key=lambda i: (i["createdAt"], i["number"])):
        if issue["number"] in ended or any(c.issue == issue["number"] for c in out.values()):
            continue
        who = issue["author"]["login"]
        found = find_units(issue["title"]) or find_units(issue.get("body", ""))
        if not found:
            actions.append(f"refuse #{issue['number']} ({who}): no unit named; ask for one like C1.S1_1_1_2.Proofs2")
            continue
        unit = found[0]
        if units is not None and unit not in units:
            actions.append(f"refuse #{issue['number']} ({who}): unknown unit {unit}")
            continue
        if unit in out:
            actions.append(f"refuse #{issue['number']} ({who}): {unit} is held by {out[unit].handle}"
                           f" (#{out[unit].issue}); suggest another unit")
            continue
        limit = LIMIT if who in merged else LIMIT_NEW
        if held.get(who, 0) >= limit:
            actions.append(f"refuse #{issue['number']} ({who}): already holds {held[who]} unit(s), limit {limit}")
            continue
        out[unit] = Claim(unit, who, date_of(issue["createdAt"]), issue["number"])
        held[who] = held.get(who, 0) + 1
        actions.append(f"accept #{issue['number']}: {unit} to {who}; label `claimed`, comment the accept text")
    return out, actions


def cmd_sync(args) -> int:
    claims = read(args.claims) if args.claims.exists() else {}
    issues = json.loads(Path(args.issues).read_text())
    prs = json.loads(Path(args.prs).read_text())
    today = dt.date.fromisoformat(args.today) if args.today else dt.date.today()
    new, actions = sync(claims, issues, prs, today, set(args.merged or []), known_units())
    text = render(new)
    if args.write:
        args.claims.write_text(text)
    else:
        sys.stdout.write(text)
    print("\n# actions", file=sys.stderr)
    for a in actions:
        print(f"- {a}", file=sys.stderr)
    return 0


LEMMA_NEW = re.compile(r"OSR/Rubi/C\d+/S[0-9A-Za-z_]+/Lemmas/[A-Z][A-Za-z0-9]*\.lean")
TOOLKIT_NEW = re.compile(r"OSR/Toolkit/[A-Z][A-Za-z0-9]*\.lean")


LAYOUT_PATH, NOTES_PATH = "data/layout-v2.tsv", "data/rule-notes.tsv"
VARIANT_SUFFIX = re.compile(r"(?:_[a-z][a-z0-9]*)*_(?:nondegenerate|corrected)")


def added_lines(base: str, head: str) -> list[str] | None:
    """The lines `head` adds to `base`, or None if it changes, removes, or moves one."""
    if "\r" in head or (head and not head.endswith("\n")):
        return None
    old, out = base.split("\n")[:-1], []
    i = 0
    for line in head.split("\n")[:-1]:
        if i < len(old) and line == old[i]:
            i += 1
        else:
            out.append(line)
    return out if i == len(old) else None


def variant_problems(texts: dict[str, tuple[str, str]], held_units: set[str]) -> list[str]:
    """Problems with the additions to the layout and the notes; `texts` maps each changed
    path to its text before and after."""
    problems, new = [], set()
    if LAYOUT_PATH in texts:
        base, head = texts[LAYOUT_PATH]
        added = added_lines(base, head)
        if added is None:
            return [f"{LAYOUT_PATH}: existing lines may not change; only add rows of new variants"]
        rows = {c[0]: c for c in (line.split("\t") for line in base.splitlines()
                                  if not line.startswith("#")) if len(c) == len(COLUMNS_LAYOUT)}
        for line in added:
            row = line.split("\t")
            if len(row) != len(COLUMNS_LAYOUT):
                problems.append(f"{LAYOUT_PATH}: not a layout row: {line[:80]!r}")
                continue
            rid = row[0]
            parent = next((rid[:m] for m in range(len(rid) - 1, 0, -1)
                           if rid[:m] in rows and VARIANT_SUFFIX.fullmatch(rid[m:])), None)
            if parent is None or rid in rows or rid in new:
                problems.append(f"{LAYOUT_PATH}: {rid!r} is not a new variant of a listed rule")
                continue
            old = rows[parent]
            decl = old[4] + rid[len(parent):]
            theorems = " ".join(decl + t.removeprefix(old[4]) for t in old[5].split())
            if row != [rid, *old[1:4], decl, theorems]:
                problems.append(f"{LAYOUT_PATH}: the row of {rid} must be its parent's with the "
                                f"declaration {decl} and its theorem names")
            elif normalize(old[3]) not in held_units:
                problems.append(f"{LAYOUT_PATH}: {rid} is not in a unit you hold")
            else:
                new.add(rid)
    if NOTES_PATH in texts:
        added = added_lines(*texts[NOTES_PATH])
        if added is None:
            return problems + [f"{NOTES_PATH}: existing lines may not change; only add notes of new variants"]
        for line in added:
            rid, _, note = line.partition("\t")
            if rid not in new:
                problems.append(f"{NOTES_PATH}: {rid[:80]!r} is not a variant this change adds")
            elif not re.fullmatch(r"(strengthened|corrected): [^\x00-\x1f\x7f]+", note):
                problems.append(f"{NOTES_PATH}: the note of {rid} must be one text starting "
                                f"`strengthened:` or `corrected:`")
    return problems


def scope(author: str, changes: list[tuple[str, str]], claims: dict[str, Claim],
          texts: dict[str, tuple[str, str]] | None = None) -> list[str]:
    """Reasons the change is out of scope; empty when it is in scope. `texts` has the text
    before and after of the layout and the notes, when they changed."""
    held = {layout_mod.unit_path(c.unit) for c in claims.values() if c.handle == author}
    sections = {p.rsplit("/", 1)[0] for p in held}
    texts = {p: t for p, t in (texts or {}).items() if p in (LAYOUT_PATH, NOTES_PATH)}
    problems = variant_problems(texts, {c.unit for c in claims.values() if c.handle == author})
    for status, path in changes:
        if status == "M" and path in texts:
            continue
        if path in held and status[0] in "AM":
            continue
        if status[0] == "A" and LEMMA_NEW.fullmatch(path) and path.rsplit("/", 2)[0] in sections:
            continue
        if status[0] == "A" and TOOLKIT_NEW.fullmatch(path):
            continue
        why = "not a unit you hold" if path.startswith("OSR/Rubi/") and "/Proofs" in path else \
            "only new lemma or toolkit modules may be added" if status[0] == "A" else \
            "outside your claim"
        problems.append(f"{status} {path}: {why}")
    return problems


def cmd_scope(args) -> int:
    text = sys.stdin.read() if args.changes == "-" else Path(args.changes).read_text()
    changes = []
    for line in text.splitlines():
        parts = line.split("\t")
        if len(parts) >= 2:
            # a rename counts as deleting its old path and adding its new one
            changes.append(("A" if parts[0].startswith("R") else parts[0], parts[-1]))
            if parts[0].startswith("R"):
                changes.append(("D", parts[1]))
    texts = {}
    if args.base:
        def git(*a: str) -> str:
            return subprocess.run(["git", "-C", str(ROOT), *a], check=True, capture_output=True,
                                  text=True, encoding="utf-8").stdout
        base = git("merge-base", args.base, "HEAD").strip()
        texts = {p: (git("show", f"{base}:{p}"), git("show", f"HEAD:{p}"))
                 for status, p in changes if status == "M" and p in (LAYOUT_PATH, NOTES_PATH)}
    problems = scope(args.author, changes, read(args.claims), texts)
    for p in problems:
        print(p)
    print("in scope" if not problems else f"{len(problems)} change(s) out of scope")
    return 1 if problems else 0


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--claims", type=Path, default=CLAIMS)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("check")
    s = sub.add_parser("sync")
    s.add_argument("issues")
    s.add_argument("prs")
    s.add_argument("--today")
    s.add_argument("--merged", nargs="*", help="handles with a merged pull request")
    s.add_argument("--write", action="store_true")
    s = sub.add_parser("scope")
    s.add_argument("author")
    s.add_argument("changes")
    s.add_argument("--base", help="the revision CHANGES compares with")
    args = ap.parse_args(argv)
    return {"check": cmd_check, "sync": cmd_sync, "scope": cmd_scope}[args.cmd](args)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
