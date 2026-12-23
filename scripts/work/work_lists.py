#!/usr/bin/env python3
"""Write the work lists: one page per unit of work, an index, and good first proofs.

    python3 scripts/work/work_lists.py [--status site/data.json] [--layout data/layout-v2.tsv]
                                       [--claims data/claims.tsv] [--out generated/work]

Everything comes from generated data: the status inventory (`site/data.json`,
written by `just status`), the rule lists in `data/`, the layout
(`data/layout-v2.tsv`, or the provisional one `layout.derive` computes), and
the claims file. Nothing here is maintained by hand; run `just work` after
`just status`.

A unit is one `Proofs<k>` module: at most 25 rules, one owner at a time. For
each open rule a unit page gives its statement, what is open, and signals of
how hard it is:

- the most similar proved rule (same chapter, compared on the heads its
  pattern, conditions, and result use) and that rule's theorem, to copy from;
- whether its exponents are integers only (then a v1 proof is complete) or
  need the non-integer power extension `fractional_powers/1`;
- the residual integrals and substitutions its result leaves, and the special
  functions it uses;
- a difficulty estimate (easy, medium, hard) from all of these.

Outputs, under `--out`: `index.md`, `good-first-proofs.md`,
`units/<unit>.md`, and `work.json` (the same data, for agents and the site).
"""

from __future__ import annotations

import argparse
import collections
import csv
import json
import sys
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import claims as claims_mod  # noqa: E402
import fullform as ff  # noqa: E402
import layout as layout_mod  # noqa: E402
import scratch as scratch_mod  # noqa: E402

ROOT = layout_mod.ROOT
REPO = "https://github.com/Sharom-Labs/OSR-Lean"
GUIDE = f"{REPO}/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn"
# "x" is not open: a rule without a statement has no unit, and a stated rule is unsupported only
# in a domain where a proof is impossible or would be vacuous.
OPEN = {"u", "i", "iv"}
PROVED = {"p", "pv"}
SPECIAL = {"Erf", "Erfc", "Erfi", "PolyLog", "ProductLog", "Gamma", "LogGamma", "EllipticE",
           "EllipticF", "EllipticPi", "FresnelS", "FresnelC", "Hypergeometric2F1", "AppellF1",
           "CosIntegral", "SinIntegral", "CoshIntegral", "SinhIntegral", "ExpIntegralE",
           "ExpIntegralEi", "LogIntegral", "Zeta", "PolyGamma", "Beta", "HypergeometricPFQ"}
# A result that only says Rubi gives up: the rule is true by reflexivity or not
# an integration rule at all, so it teaches nothing to a newcomer.
PLACEHOLDERS = {"Unintegrable", "CannotIntegrate"}
TASKS = {
    "i": "prove under fractional_powers/1 (the v1 proof covers integer exponents only)",
    "iv": "prove under fractional_powers/1 (the v1 proof covers integer exponents only)",
    "u": "prove or refute",
}
LABELS = {"p": "proved", "pv": "proved", "i": "integer exponents only", "iv": "integer exponents only",
          "pd": "proved on part of the domain",
          "r": "refuted", "u": "unproved", "x": "unsupported", "ns": "not started",
          "nm": "not yet stated"}


@dataclass
class Rule:
    pattern: str = ""
    conditions: str = ""
    result: str = ""
    tree: tuple = ()
    features: collections.Counter = field(default_factory=collections.Counter)


def read_rules() -> dict[tuple[str, str, int], Rule]:
    """Rules of both lists by (kind, section path, number): kind `r` for the
    release list, `o`/`l` for the later list (4.16.1 / list numbering)."""
    out: dict[tuple[str, str, int], Rule] = {}
    for name, kind in (("rubi-release-rules.tsv", None), ("rubi-rules.tsv", None)):
        with (ROOT / "data" / name).open(newline="") as f:
            for r in csv.DictReader(f, delimiter="\t"):
                k = "r" if name.startswith("rubi-release") else ("o" if r["rubi_version"] == "4.16.1" else "l")
                pattern, conds, result = (ff.safe_parse(r[c]) for c in ("pattern", "conditions", "result"))
                feats = collections.Counter()
                for tag, t in (("p", pattern), ("c", conds), ("r", result)):
                    for h in ff.heads(t):
                        feats[f"{tag}:{h}"] += 1
                out[(k, r["section"], int(r["rule"]))] = Rule(
                    r["pattern"], r["conditions"], r["result"], (pattern, conds, result), feats)
    return out


def similarity(a: collections.Counter, b: collections.Counter) -> float:
    inter = sum((a & b).values())
    union = sum((a | b).values())
    return inter / union if union else 0.0


def exponent_signal(rule: Rule, heads: bool = False) -> str:
    plain, full = ("a `_v2_` proof", "with a `_v2fractional_` proof") if heads \
        else ("a v1 proof", "under fractional_powers/1")
    pattern, conds, _ = rule.tree
    syms, fractional = ff.exponent_symbols(pattern)
    if fractional:
        return "non-integer exponent: needs fractional_powers/1"
    free = syms - ff.integer_forced(conds)
    if not syms:
        return f"no symbolic exponent: {plain} is complete"
    if not free:
        return f"integer exponents only: {plain} is complete"
    return f"symbolic exponent ({', '.join(sorted(free))}): fully proved only {full}"


def difficulty(rule: Rule, best: float, same_section: bool, task: str, finding: str) -> tuple[str, float]:
    _, _, result = rule.tree
    score = ff.size(result) / 12
    score += 3 * ff.count_head(result, "Int") + 2 * ff.count_head(result, "Subst")
    score += 4 * len(SPECIAL & set(ff.heads(result)))
    if "fractional" in task:
        score += 1.5
    if "heuristic:" in finding:
        score += 1
    score -= 4 * best + (1.5 if same_section and best >= 0.6 else 0)
    return ("easy" if score <= 2.5 else "medium" if score <= 6 else "hard"), round(score, 2)


def locator(sec: dict, row: dict) -> tuple[str, str, int]:
    return row.get("k", "r"), sec["path"], row["n"]


def best_theorem(row: dict, domain: str) -> str:
    for rec in row.get("recs", []):
        if rec.get(domain) in PROVED:
            name = rec.get("t" + domain) or ""
            if name:
                return name
    return ""


def build(status: dict, placements: dict, claims: dict[str, claims_mod.Claim]) -> dict:
    rules = read_rules()
    secs = status["sections"]
    proved_by_chapter: dict[int, list[tuple[dict, dict, Rule]]] = collections.defaultdict(list)
    for row in status["rows"]:
        sec = secs[row["s"]]
        rule = rules.get(locator(sec, row))
        if rule and (row["R"] in PROVED or row["C"] in PROVED):
            proved_by_chapter[sec["ch"]].append((row, sec, rule))
    proof_module = {}
    for p in placements.values():
        for t in p.theorems:
            proof_module[t] = p.proofs_module

    units: dict[str, dict] = {}
    for row in status["rows"]:
        if not (row["R"] in OPEN or row["C"] in OPEN):
            continue
        sec = secs[row["s"]]
        why = row.get("why", "")
        ids = layout_mod.row_ids(row, sec)
        place = next((placements[i] for i in ids if i in placements), None)
        if place is None:
            continue
        rule = rules.get(locator(sec, row)) or Rule()
        best, best_row, best_sec = 0.0, None, None
        for prow, psec, prule in proved_by_chapter[sec["ch"]]:
            s = similarity(rule.features, prule.features) + (0.05 if psec is sec else 0)
            if s > best:
                best, best_row, best_sec = s, prow, psec
        best = min(best, 1.0)
        heads = scratch_mod.has_heads(place)
        open_domains = [d for d in "RC" if row[d] in OPEN]
        status_code = row["R"] if row["R"] in OPEN else row["C"]
        task = TASKS[status_code]
        finding = next((r.get("f", "") for r in row.get("recs", []) if r.get("f")), "") or why
        level, score = difficulty(rule, best, best_sec is sec, task, finding)
        example = None
        if best_row is not None:
            theorem = best_theorem(best_row, "R") or best_theorem(best_row, "C")
            example = {
                "rule": f"{best_sec['num']} #{best_row['n']}",
                "theorem": theorem,
                "module": proof_module.get(theorem, ""),
                "similarity": round(best, 2),
            }
        item = {
            "rule": f"{sec['num']} #{row['n']}",
            "numbering": layout_mod.KIND_NAMES.get(row.get("k", "r"), "release"),
            "id": place.id,
            "declaration": place.rule_declaration,
            "theorems": [t for t in place.theorems
                         if any(t.endswith({"R": "_real", "C": "_complex"}[d]) for d in open_domains)
                         and (not heads or "_v2" in t)],
            "status": {"R": LABELS.get(row["R"], row["R"]), "C": LABELS.get(row["C"], row["C"])},
            "open": open_domains,
            "task": task,
            "pattern": rule.pattern,
            "conditions": rule.conditions,
            "result": rule.result,
            "exponents": exponent_signal(rule, heads) if rule.tree else "",
            "residual_integrals": ff.count_head(rule.tree[2], "Int") if rule.tree else 0,
            "placeholder_result": any(h in ff.heads(rule.tree[2]) for h in PLACEHOLDERS) if rule.tree else False,
            "special_functions": sorted(SPECIAL & set(ff.heads(rule.tree[2]))) if rule.tree else [],
            "finding": finding,
            "difficulty": level,
            "score": score,
            "similar": example,
        }
        u = units.setdefault(place.unit, {
            "unit": place.unit, "path": place.path, "section": sec["num"], "title": sec["title"],
            "chapter": sec["ch"], "provisional": place.provisional, "items": []})
        u["items"].append(item)
    for u in units.values():
        u["items"].sort(key=lambda i: (i["score"], i["rule"]))
        c = claims.get(u["unit"])
        u["claimed_by"] = c.handle if c else ""
        u["counts"] = dict(collections.Counter(i["difficulty"] for i in u["items"]))
    return {"commit": status["meta"].get("commit", ""), "units": dict(sorted(units.items()))}


def good_first(data: dict, limit: int = 60, per_unit: int = 2) -> list[dict]:
    """Easy, real-domain rules with a close proved neighbour, no heuristic
    finding, in unclaimed units, spread over units."""
    pool = []
    for u in data["units"].values():
        if u["claimed_by"]:
            continue
        for i in u["items"]:
            sim = (i["similar"] or {}).get("similarity", 0)
            if i["difficulty"] == "easy" and "R" in i["open"] and sim >= 0.6 \
                    and i["status"]["R"] != LABELS["x"] and not i["placeholder_result"] \
                    and "heuristic:" not in i["finding"] and not i["special_functions"] \
                    and i["residual_integrals"] <= 1:
                pool.append((i["score"], -sim, u["unit"], i))
    pool.sort(key=lambda t: t[:3])
    taken = collections.Counter()
    out = []
    for _, _, unit, i in pool:
        if taken[unit] < per_unit:
            taken[unit] += 1
            out.append({"unit": unit, **i})
        if len(out) == limit:
            break
    return out


def md_rule(i: dict) -> str:
    lines = [f"### {i['rule']} `{i['declaration'].rsplit('.', 1)[-1]}` ({i['difficulty']})", ""]
    lines.append(f"- Open: {', '.join({'R': 'ℝ', 'C': 'ℂ'}[d] for d in i['open'])}; "
                 f"ℝ {i['status']['R']}, ℂ {i['status']['C']}. Task: {i['task']}.")
    v2 = any("_v2" in t for t in i["theorems"][:2])
    lines.append(f"- Theorems to add: {', '.join('`' + t.rsplit('.', 1)[-1] + '`' for t in i['theorems'][:2])}"
                 f" (or {'`_v2fractional_`' if v2 else '`_fractional_`'}, `_counterexample_` forms; "
                 "CONTRIBUTING.md, Names).")
    if i["exponents"]:
        lines.append(f"- Exponents: {i['exponents']}.")
    extra = []
    if i["residual_integrals"]:
        extra.append(f"{i['residual_integrals']} residual integral(s)")
    if i["special_functions"]:
        extra.append("special functions " + ", ".join(i["special_functions"]))
    if extra:
        lines.append(f"- Result has {'; '.join(extra)}.")
    s = i["similar"]
    if s and s["theorem"]:
        where = f" in `{s['module']}`" if s["module"] else ""
        lines.append(f"- Closest proved rule: {s['rule']}, `{s['theorem']}`{where} "
                     f"(similarity {s['similarity']}).")
    if i["finding"]:
        lines.append(f"- Finding: {i['finding'][:300]}")
    lines += ["", "```", f"pattern:    {i['pattern']}", f"conditions: {i['conditions']}",
              f"result:     {i['result']}", "```", ""]
    return "\n".join(lines)


def write(data: dict, first: list[dict], out: Path) -> None:
    (out / "units").mkdir(parents=True, exist_ok=True)
    (out / "work.json").write_text(json.dumps({**data, "good_first": first}, ensure_ascii=False, indent=1))
    rows = ["# Work board", "", f"Generated from the status at `{data['commit']}`. "
            "One row per unit of work (a `Proofs<k>` module). Claim a unit before you start: "
            f"[CONTRIBUTING.md]({REPO}/blob/main/CONTRIBUTING.md#claim-a-unit).", "",
            "| Unit | Section | Open rules | Easy / medium / hard | Claimed by |", "|---|---|---|---|---|"]
    for u in data["units"].values():
        c = u["counts"]
        rows.append(f"| [{u['unit']}](units/{u['unit']}.md) | {u['section']} {u['title']} | {len(u['items'])} | "
                    f"{c.get('easy', 0)} / {c.get('medium', 0)} / {c.get('hard', 0)} | {u['claimed_by'] or 'open'} |")
    (out / "index.md").write_text("\n".join(rows) + "\n")
    for u in data["units"].values():
        head = [f"# {u['unit']}: {u['section']} {u['title']}", "",
                f"File: `{u['path']}`. Claimed by: {u['claimed_by'] or 'nobody (open)'}.",
                f"Worked example: [CONTRIBUTING.md]({GUIDE}).", ""]
        if u["provisional"]:
            head += ["Layout provisional: computed before core v2 wrote `data/layout-v2.tsv`.", ""]
        head += [f"{len(u['items'])} open rules, easiest first.", ""]
        (out / "units" / f"{u['unit']}.md").write_text("\n".join(head) + "\n".join(md_rule(i) for i in u["items"]))
    lines = ["# Good first proofs", "",
             "Easy rules over ℝ in unclaimed units, each with a close proved rule to copy from. "
             "Claim the unit (the whole file) first; at most two picks per unit.", ""]
    for i in first:
        lines.append(f"## [{i['unit']}](units/{i['unit']}.md)\n")
        lines.append(md_rule(i))
    (out / "good-first-proofs.md").write_text("\n".join(lines))


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--status", type=Path, default=ROOT / "site" / "data.json")
    ap.add_argument("--layout", type=Path, default=layout_mod.LAYOUT)
    ap.add_argument("--claims", type=Path, default=ROOT / "data" / "claims.tsv")
    ap.add_argument("--out", type=Path, default=ROOT / "generated" / "work")
    args = ap.parse_args(argv)
    status = json.loads(args.status.read_text())
    placements = layout_mod.load(status, args.layout)
    claims = claims_mod.read(args.claims) if args.claims.exists() else {}
    data = build(status, placements, claims)
    first = good_first(data)
    write(data, first, args.out)
    n = sum(len(u["items"]) for u in data["units"].values())
    print(f"work lists: {len(data['units'])} units, {n} open rules, {len(first)} good first proofs -> {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
