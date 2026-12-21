"""The rule → module layout of core v2, read from `data/layout-v2.tsv`.

`data/layout-v2.tsv` is written by the rule generator (core v2). It is the one
place that says which file a rule's proofs live in and what they are called.
Columns, tab-separated, one rule (or variant) per line after the header:

| Column | Content | Example |
|---|---|---|
| `id` | the rule's interchange id | `integration.rubi_1_1_1_2_r5` |
| `section` | the Rubi section, dotted | `1.1.1.2` |
| `stated_module` | the generated module stating it | `OSR.Rubi.C1.S1_1_1_2.Stated` |
| `proofs_module` | the only module its proofs may live in (the unit of work) | `OSR.Rubi.C1.S1_1_1_2.Proofs` |
| `rule_declaration` | the `CRule` declaration | `OSR.Rubi.S1_1_1_2.rule5` |
| `theorems` | the names the exporter looks up, space-separated | `OSR.Rubi.S1_1_1_2.rule5_real …` |

Until the core v2 branch writes the real file, `derive()` computes the same
columns from the status data with the agreed conventions (25 rules per
`Proofs<k>`, release-numbered rules first, list-only rules after), so the work
lists and claims tools run today. Derived rows are marked provisional.
"""

from __future__ import annotations

import csv
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LAYOUT = ROOT / "data" / "layout-v2.tsv"
FIXTURE = Path(__file__).resolve().parent / "fixtures" / "layout-v2.tsv"
COLUMNS = ["id", "section", "stated_module", "proofs_module", "rule_declaration", "theorems"]
CHUNK = 25
KIND_ORDER = {"r": 0, "o": 1, "l": 2}
KIND_NAMES = {"r": "release", "o": "4.16.1", "l": "list"}


@dataclass(frozen=True)
class Placement:
    id: str
    section: str
    stated_module: str
    proofs_module: str
    rule_declaration: str
    theorems: tuple[str, ...]
    provisional: bool = False

    @property
    def unit(self) -> str:
        """The unit of work: the proofs module without `OSR.Rubi.`, e.g. `C1.S1_1_1_2.Proofs2`."""
        return self.proofs_module.removeprefix("OSR.Rubi.")

    @property
    def path(self) -> str:
        return self.proofs_module.replace(".", "/") + ".lean"


def unit_path(unit: str) -> str:
    return "OSR/Rubi/" + unit.replace(".", "/") + ".lean"


def read(path: Path) -> dict[str, Placement]:
    out: dict[str, Placement] = {}
    with path.open(newline="") as f:
        rows = csv.DictReader((line for line in f if not line.startswith("#")), delimiter="\t")
        missing = set(COLUMNS) - set(rows.fieldnames or [])
        if missing:
            raise SystemExit(f"{path}: missing columns {sorted(missing)}")
        for r in rows:
            p = Placement(r["id"], r["section"], r["stated_module"], r["proofs_module"],
                          r["rule_declaration"], tuple(r["theorems"].split()))
            if p.id in out:
                raise SystemExit(f"{path}: rule {p.id} placed twice")
            out[p.id] = p
    return out


def write(path: Path, placements: list[Placement], comment: str = "") -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", newline="") as f:
        if comment:
            f.write(f"# {comment}\n")
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(COLUMNS)
        for p in placements:
            w.writerow([p.id, p.section, p.stated_module, p.proofs_module, p.rule_declaration,
                        " ".join(p.theorems)])


def section_ident(sec: dict) -> str:
    """`S1_1_1_2`; a section in Rubi 4.16.1 numbering whose number the release
    reuses gets the suffix `List`, as its stated module does today."""
    return "S" + sec["num"].replace(".", "_") + ("List" if sec.get("old") else "")


def theorem_names(decl: str) -> tuple[str, ...]:
    return tuple(f"{decl}_{kind}{d}" for kind in ("", "fractional_", "v2_", "counterexample_")
                 for d in ("real", "complex"))


def row_ids(row: dict, sec: dict) -> list[str]:
    """The interchange ids of a status row: its records', or the id core v2 will give it."""
    ids = sorted({"integration." + r["id"] for r in row.get("recs", [])})
    if ids:
        return ids
    digits = sec["num"].replace(".", "_")
    if row.get("k", "r") == "r":
        return [f"integration.release4173_{digits}_r{row['n']}"]
    return [f"integration.rubi_{digits}_r{row['n']}"]


def derive(status: dict) -> dict[str, Placement]:
    """Placements computed from `site/data.json` with the agreed v2 conventions."""
    secs = status["sections"]
    by_sec: dict[int, list[dict]] = {}
    for row in status["rows"]:
        by_sec.setdefault(row["s"], []).append(row)
    out: dict[str, Placement] = {}
    for s, rows in by_sec.items():
        sec = secs[s]
        ident = section_ident(sec)
        base = f"OSR.Rubi.C{sec['ch']}.{ident}"
        rows.sort(key=lambda r: (KIND_ORDER[r.get("k", "r")], r["n"]))
        split = len(rows) > CHUNK
        for i, row in enumerate(rows):
            module = f"{base}.Proofs{i // CHUNK + 1}" if split else f"{base}.Proofs"
            stem = "rule" if row.get("k", "r") == "r" else "listRule"
            decl = f"OSR.Rubi.{ident}.{stem}{row['n']}"
            for rid in row_ids(row, sec):
                variant = ""
                for q, name in (("_nondegenerate", "_nondegenerate"), ("_corrected", "_corrected")):
                    if q in rid:
                        variant = name
                d = decl + variant
                out.setdefault(rid, Placement(rid, sec["num"], f"{base}.Stated", module, d,
                                              theorem_names(d), provisional=True))
    return out


def load(status: dict, path: Path | None = None) -> dict[str, Placement]:
    """The real layout if it exists, else the derived one."""
    path = path or LAYOUT
    if path.exists():
        return read(path)
    return derive(status)
