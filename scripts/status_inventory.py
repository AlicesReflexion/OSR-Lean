#!/usr/bin/env python3
"""Status inventory of Rubi's integration rules in OSR.

Reads an export directory written by `just export` (`integration.osr.json`
and `integration.report.json`) and the vendored Rubi rule lists in `data/`,
and writes `site/data.json` (the status page's
data), `STATUS.md`, and the status block of `README.md`. With `--issues DIR`
it also writes one tracking-issue body per chapter.

    python3 scripts/status_inventory.py EXPORT_DIR [--rules TSV] [--release-rules TSV]
        [--commit REV] [--issue-map FILE] [--issues DIR]

Rules are identified across the rule list (`data/rubi-rules.tsv`) and the
Rubi 4.17.3.0 release (`data/rubi-release-rules.tsv`) by their pattern,
conditions, and result after normalization (`Star` read as `Multiply`, `Add`
and `Multiply` flattened, commutative arguments sorted, conditions compared
as a set, pattern variables renamed in order of first appearance). Each
distinct rule of the list is one row, placed at its section and number in
the release where the release has it, else at its 4.16.1 or list locator; the
row keeps every other locator. Rules of the release alone that are stated in
Lean (`rubi@<commit>:` legacy ids) or listed as not migrated are separate
release entries.

A row gets one status per domain, the best over the v1 records of all its
locators (the rule as transcribed and its strengthened, corrected, or
generalized variants): proved > proved with a provisional mapping > unproved
> unsupported > refuted. Rows without a record are "not migrated" if the
report lists them and "not started" otherwise.

Output is deterministic for the same inputs. Standard library only.
"""

from __future__ import annotations

import argparse
import collections
import json
import pathlib
import re
import sys

REPO_URL = "https://github.com/Sharom-Labs/OSR-Lean"
SITE_URL = "https://sharom-labs.github.io/OSR-Lean/"
CONTRIBUTING_URL = REPO_URL + "/blob/main/CONTRIBUTING.md"
ROOT = pathlib.Path(__file__).resolve().parent.parent

# Status codes used in data.json, best first within a domain.
LABELS = {
    "p": "proved",
    "pv": "proved, mapping provisional",
    "u": "unproved",
    "x": "unsupported",
    "r": "refuted",
    "nm": "not migrated",
    "ns": "not started",
}
RANK = {"p": 5, "pv": 4, "u": 3, "x": 2, "r": 1}
ORDER = ["p", "pv", "r", "u", "x", "nm", "ns"]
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


def load_rules(tsv: pathlib.Path):
    """Rules of a vendored list: (section path, rule number, Rubi version, canonical forms)."""
    out = []
    with tsv.open(encoding="utf-8") as f:
        header = f.readline().rstrip("\n").split("\t")
        col = {name: i for i, name in enumerate(header)}
        for line in f:
            c = line.rstrip("\n").split("\t")
            out.append((c[col["section"]], int(c[col["rule"]]), c[col["rubi_version"]],
                        canonical_rule(c[col["pattern"]], c[col["conditions"]], c[col["result"]])))
    return out


def record_status(v: dict) -> str:
    s = v["status"]
    if s == "proved":
        return "p" if v.get("certified") else "pv"
    return {"counterexample": "r", "unproved": "u", "unsupported": "x"}[s]


def first_finding(rule: dict) -> str:
    f = rule.get("findings") or ""
    if isinstance(f, list):
        f = f[0] if f else ""
    f = " ".join(str(f).split())
    return f if len(f) <= 280 else f[:277] + "…"


def build(export: dict, report: dict, rules: list, release_rules: list, issue_map: dict, commit: str):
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
    for rule in export["rules"]:
        parsed = parse_legacy(rule.get("legacy_id"))
        node = by_key[parsed[2]].get(parsed[:2]) if parsed else None
        if node is None:
            unknown.append(f"{rule['id']} ({rule.get('legacy_id')})")
            continue
        st = {DOMAINS[v["domain"]]: v for v in rule["verification"]}
        recs_of[node].append({
            "id": rule["id"].removeprefix("integration."),
            "R": record_status(st["R"]),
            "C": record_status(st["C"]),
            "tR": st["R"].get("theorem", ""),
            "tC": st["C"].get("theorem", ""),
            "f": first_finding(rule),
        })
    why_of = {}
    for x in report["not_migrated"]:
        parsed = parse_legacy(x["legacy_id"])
        node = by_key[parsed[2]].get(parsed[:2]) if parsed else None
        if node is None:
            unknown.append(f"not migrated: {x['legacy_id']}")
            continue
        why_of[node] = " ".join(x["reason"].split())
    if unknown:
        sys.exit("legacy ids not in data/rubi-rules.tsv or data/rubi-release-rules.tsv:\n  "
                 + "\n  ".join(unknown[:20]))

    # One row per rule: every rule of the list, and each rule of the release
    # alone that is stated in Lean or listed as not migrated (a separate
    # release entry). Its home is its release locator where the release has
    # it, else its 4.16.1 locator, else its list locator.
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
        stated = [i for i in group if i in recs_of or i in why_of]
        if not listed and not stated:
            continue
        group = sorted(group, key=loc_key)
        row = {"locs": [locs[i] for i in group], "recs": [r for i in group for r in recs_of.get(i, [])]}
        if not listed:
            row["rel"] = 1
        whys = [why_of[i] for i in group if i in why_of]
        row["recs"].sort(key=lambda r: r["id"])
        if row["recs"]:
            for d in "RC":
                row[d] = max((r[d] for r in row["recs"]), key=RANK.__getitem__)
        elif whys:
            row["R"] = row["C"] = "nm"
            row["why"] = whys[0]
        else:
            row["R"] = row["C"] = "ns"
        rows.append(row)
        if listed:
            merge["list_rules"] += len(listed)
            merge["release_merged"] += sum(1 for i in stated if locs[i][0] == "r")
            merge["home_" + locs[group[0]][0]] += 1
    # Sections: every path a locator names, in chapter and numeric order.
    release_paths = {path for path, *_ in release_rules}
    paths = sorted({loc[1] for row in rows for loc in row["locs"]},
                   key=lambda p: (chapter_of(p)[0], section_key(p)))
    sec_index = {p: i for i, p in enumerate(paths)}
    rows.sort(key=lambda r: (sec_index[r["locs"][0][1]], bool(r.get("rel")),
                             kind_rank[r["locs"][0][0]], r["locs"][0][2]))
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
            c["R"][r["R"]] += 1
            c["C"][r["C"]] += 1
        return {"total": c["total"], "R": {k: c["R"][k] for k in ORDER if c["R"][k]},
                "C": {k: c["C"][k] for k in ORDER if c["C"][k]}}

    main_rows = [r for r in rows if not r.get("rel")]
    rel_rows = [r for r in rows if r.get("rel")]
    for s in sections:
        s["rubi"] = counts(r for r in main_rows if r["locs"][0][1] == s["path"])
        s["release"] = counts(r for r in rel_rows if r["locs"][0][1] == s["path"])
    for c in chapters.values():
        c["rubi"] = counts(r for r in main_rows if chapter_of(r["locs"][0][1])[0] == c["num"])
        c["release"] = counts(r for r in rel_rows if chapter_of(r["locs"][0][1])[0] == c["num"])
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
        "release_entries": len(rel_rows),
        "release_merged": merge["release_merged"],
        "labels": LABELS,
        "kinds": KINDS,
        "order": ORDER,
        "rubi": counts(main_rows),
        "release": counts(rel_rows),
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
    if row.get("rel"):
        out["rel"] = 1
    if row.get("why"):
        out["why"] = row["why"]
    if row["recs"]:
        out["recs"] = row["recs"]
    return out


# ---------------------------------------------------------------- STATUS.md

def proved_c(c: dict) -> int:
    return c.get("p", 0) + c.get("pv", 0)


def toolchain(m: dict) -> str:
    return "Lean " + m["lean_toolchain"].split(":")[-1] + ", Mathlib `" + m["mathlib_revision"][:7] + "`"


def snapshot(m: dict) -> str:
    at = f" at commit `{m['commit']}`" if m["commit"] else ""
    return f"the export of the main line{at} ({toolchain(m)})"


def sec_name(s: dict) -> str:
    return f"{s['num']} {s['title']}" + (" (Rubi 4.16.1 numbering)" if s.get("old") else "")


def placement(m: dict) -> str:
    return (f"Each rule is counted once, at its section and number in the Rubi 4.17.3.0 release; "
            f"{fmt(m['home_416'] + m['home_list'])} rules that the release lacks keep their place in the "
            f"rule list. The list's {fmt(m['list_rules'])} rules are {fmt(m['rubi_rules'])} distinct rules: "
            "rules with the same pattern, conditions, and result, up to the names of pattern variables, "
            "are the same rule, wherever they appear.")


def status_md(data: dict) -> str:
    m = data["meta"]
    t = m["rubi"]
    lines = [
        "# Status of Rubi's integration rules",
        "",
        "<!-- Generated by scripts/status_inventory.py; do not edit. -->",
        "",
        f"Status of the {fmt(m['rubi_rules'])} distinct Rubi rules in `data/rubi-rules.tsv`, per domain, "
        f"from {snapshot(m)}, which has {fmt(m['records'])} rule records. {placement(m)} "
        "A rule counts as proved if it, or a strengthened or corrected variant of it, has a Lean proof. "
        "Proofs on working branches appear here after the next export. "
        f"The status page is <{SITE_URL}>; [CONTRIBUTING.md](CONTRIBUTING.md) explains how to help.",
        "",
        "| Status | ℝ | ℂ |",
        "|---|--:|--:|",
    ]
    for k in ORDER:
        r, c = t["R"].get(k, 0), t["C"].get(k, 0)
        if r or c:
            lines.append(f"| {LABELS[k]} | {fmt(r)} | {fmt(c)} |")
    lines.append(f"| **total** | {fmt(t['total'])} | {fmt(t['total'])} |")
    rel = m["release"]
    lines += [
        "",
        f"Of the export's {fmt(m['release_merged'] + m['release_entries'])} entries from the Rubi 4.17.3.0 "
        f"release, {fmt(m['release_merged'])} state a rule of the list and are counted with it. The other "
        f"{fmt(m['release_entries'])} state rules the list lacks and are counted separately "
        f"(ℝ: {fmt(rel['R'].get('p', 0))} proved, {fmt(rel['R'].get('r', 0))} refuted; "
        f"ℂ: {fmt(proved_c(rel['C']))} proved, {fmt(rel['C'].get('r', 0))} refuted, "
        f"{fmt(rel['C'].get('u', 0))} unproved).",
        "",
        "## By chapter",
        "",
        "| Chapter | Rules | ℝ proved | ℝ refuted | Not migrated | Not started | ℂ proved | ℂ refuted | ℂ unproved |",
        "|---|--:|--:|--:|--:|--:|--:|--:|--:|",
    ]
    for c in data["chapters"]:
        k = c["rubi"]
        if not k["total"]:
            continue
        lines.append(
            f"| {c['num']} {c['title']} | {fmt(k['total'])} | {fmt(k['R'].get('p', 0))} | {fmt(k['R'].get('r', 0))} "
            f"| {fmt(k['R'].get('nm', 0))} | {fmt(k['R'].get('ns', 0))} | {fmt(proved_c(k['C']))} "
            f"| {fmt(k['C'].get('r', 0))} | {fmt(k['C'].get('u', 0) + k['C'].get('x', 0))} |")
    lines += [
        "",
        "## By section",
        "",
        "ℂ proved includes proofs whose symbol mapping is provisional; ℂ unproved includes unsupported. "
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
            "| Section | Rules | ℝ proved | ℝ refuted | Not migrated | Not started | ℂ proved | ℂ refuted | ℂ unproved |",
            "|---|--:|--:|--:|--:|--:|--:|--:|--:|",
        ]
        for s in secs:
            k = s["rubi"]
            name = sec_name(s).replace("|", "\\|")
            lines.append(
                f"| {name} | {fmt(k['total'])} | {fmt(k['R'].get('p', 0))} | {fmt(k['R'].get('r', 0))} "
                f"| {fmt(k['R'].get('nm', 0))} | {fmt(k['R'].get('ns', 0))} | {fmt(proved_c(k['C']))} "
                f"| {fmt(k['C'].get('r', 0))} | {fmt(k['C'].get('u', 0) + k['C'].get('x', 0))} |")
    lines.append("")
    return "\n".join(lines)


# ------------------------------------------------------------- README.md

README_BEGIN = "<!-- status:begin (generated by scripts/status_inventory.py) -->"
README_END = "<!-- status:end -->"


def readme_status(data: dict) -> str:
    m = data["meta"]
    R, C = m["rubi"]["R"], m["rubi"]["C"]
    open_c = C.get("u", 0) + C.get("x", 0)
    rows = [
        README_BEGIN,
        f"Of Rubi's {fmt(m['rubi_rules'])} integration rules, from {snapshot(m)}:",
        "",
        "| | ℝ | ℂ |",
        "|---|--:|--:|",
        f"| Proved | {fmt(R.get('p', 0))} | {fmt(proved_c(C))} ({fmt(C.get('pv', 0))} with a provisional mapping) |",
        f"| Refuted as transcribed | {fmt(R.get('r', 0))} | {fmt(C.get('r', 0))} |",
        f"| Open | {fmt(R.get('u', 0) + R.get('x', 0))} | {fmt(open_c)} |",
        f"| Not migrated (mostly non-integer powers) | {fmt(R.get('nm', 0))} | {fmt(C.get('nm', 0))} |",
        f"| Not started | {fmt(R.get('ns', 0))} | {fmt(C.get('ns', 0))} |",
        "",
        f"A rule counts as proved if it, or a strengthened or corrected variant of it, is proved. "
        f"Each rule is counted once, at its place in the Rubi 4.17.3.0 release where the release has it. "
        f"Lean entries from that release that state one of these rules count with it; "
        f"the {fmt(m['release_entries'])} that state rules the list lacks are listed separately. "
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
    real = [f"proved {fmt(r.get('p', 0))}", f"refuted {fmt(r.get('r', 0))}"]
    if r.get("nm"):
        real.append(f"not migrated {fmt(r['nm'])}")
    real.append(f"not started {fmt(r.get('ns', 0))}")
    cx = [f"proved {fmt(proved_c(c))}"]
    if c.get("pv"):
        cx[0] += f" ({fmt(c['pv'])} provisional)"
    cx += [f"refuted {fmt(c.get('r', 0))}", f"unproved {fmt(c.get('u', 0))}"]
    if c.get("x"):
        cx.append(f"unsupported {fmt(c['x'])}")
    n = k["total"]
    rel = s["release"]["total"]
    extra = f"; {fmt(rel)} separate release entr{'y' if rel == 1 else 'ies'}" if rel else ""
    title = s["title"] + ("; Rubi 4.16.1 numbering" if s.get("old") else "")
    return (f"- [ ] {s['num']} ({title}): {fmt(n)} rule{'s' if n != 1 else ''} — "
            f"ℝ {', '.join(real)}; ℂ {', '.join(cx)}{extra}")


def issue_body(data: dict, c: dict) -> str:
    m = data["meta"]
    secs = [s for s in data["sections"] if s["ch"] == c["num"] and s["rubi"]["total"]]
    k = c["rubi"]
    rel = c["release"]["total"]
    lines = [
        "🤖 Generated from the status inventory; maintained by the fork's maintainer.",
        "",
        f"This issue tracks chapter {c['num']} of Rubi, {c['title'].lower()}: {fmt(k['total'])} rules in "
        f"{len(secs)} sections. Over ℝ, {fmt(k['R'].get('p', 0))} are proved, {fmt(k['R'].get('r', 0))} are "
        f"refuted as transcribed, {fmt(k['R'].get('nm', 0))} need non-integer powers or the imaginary unit, and "
        f"{fmt(k['R'].get('ns', 0))} are not started. Over ℂ, {fmt(proved_c(k['C']))} are proved, "
        f"{fmt(k['C'].get('r', 0))} are refuted, and {fmt(k['C'].get('u', 0) + k['C'].get('x', 0))} are open.",
        "",
        "**To claim a section**, comment here with its number and title. A maintainer ticks it and adds "
        "your handle. Open a draft pull request within 3 days; a claim lapses after 14 days without commits. "
        "Please take one section at a time until your first pull request is merged. "
        f"See [CONTRIBUTING.md]({m['contributing']}) for what to do and the bar a pull request must meet, "
        f"and the [status page]({SITE_URL}) for every rule's status and Lean theorems.",
        "",
        "Rules that need non-integer powers are not open yet: their interpretation is being designed. "
        "Sections follow the Rubi 4.17.3.0 release, and each rule is listed once. A section marked "
        "Rubi 4.16.1 numbering holds rules that the release lacks; the status page shows every rule's "
        "other locators.",
        "",
        "## Sections",
        "",
    ]
    lines += [section_line(s) for s in secs]
    if rel:
        lines += [
            "",
            f"The chapter also has {fmt(rel)} {'entry' if rel == 1 else 'entries'} from the Rubi 4.17.3.0 "
            "release that state rules the list lacks, listed on the status page by section.",
        ]
    lines += [
        "",
        f"Counts from {snapshot(m)}. Proofs on working branches appear after the next export, "
        "when this issue is regenerated.",
        "",
    ]
    return "\n".join(lines)


# -------------------------------------------------------------------- main

def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("export", type=pathlib.Path, help="export directory written by `just export`")
    ap.add_argument("--rules", type=pathlib.Path, default=ROOT / "data" / "rubi-rules.tsv",
                    help="vendored Rubi rule list (default: data/rubi-rules.tsv)")
    ap.add_argument("--release-rules", type=pathlib.Path, default=ROOT / "data" / "rubi-release-rules.tsv",
                    help="vendored rule list of the release (default: data/rubi-release-rules.tsv)")
    ap.add_argument("--commit", default="", help="commit of this repository the export was made from")
    ap.add_argument("--issue-map", type=pathlib.Path,
                    help='JSON object from chapter number to tracking-issue URL, e.g. {"4": "https://…/issues/12"}')
    ap.add_argument("--out", type=pathlib.Path, default=ROOT, help="repository root to write into")
    ap.add_argument("--issues", type=pathlib.Path, help="also write chapter tracking-issue bodies here")
    a = ap.parse_args(argv)

    export = json.loads((a.export / "integration.osr.json").read_text(encoding="utf-8"))
    report = json.loads((a.export / "integration.report.json").read_text(encoding="utf-8"))
    issue_map = json.loads(a.issue_map.read_text(encoding="utf-8")) if a.issue_map else {}
    rules = load_rules(a.rules)
    if not rules:
        sys.exit(f"no Rubi rules found in {a.rules}")
    data = build(export, report, rules, load_rules(a.release_rules), issue_map, a.commit)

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
    print(f"{fmt(m['list_rules'])} rules of the list -> {fmt(m['rubi_rules'])} distinct rules "
          f"(home: {fmt(m['home_release'])} release, {fmt(m['home_416'])} 4.16.1, {fmt(m['home_list'])} list); "
          f"release entries: {fmt(m['release_merged'])} merged, {fmt(m['release_entries'])} separate")
    for d in "RC":
        print(f"  {SYMBOL[d]}: " + ", ".join(f"{LABELS[k]} {fmt(v)}" for k, v in t[d].items()))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
