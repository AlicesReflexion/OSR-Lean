# Instructions for coding agents

Contributions to OSR-Lean are written by coding agents and directed by a
person who has claimed one Rubi section on its chapter's tracking issue. You
work on that section only. [CONTRIBUTING.md](CONTRIBUTING.md) has the
conventions and how-tos, and [docs/worked-example.md](docs/worked-example.md)
shows them in real files; this file is the order of work and the rules.

## Setup

1. Mathlib comes prebuilt; never compile it. If `.lake/packages` already
   exists (for example, linked to another checkout at the same Mathlib pin in
   `lake-manifest.json`), skip the download; otherwise run
   `lake exe cache get`. Either way, check before the first build:

   ```bash
   lake build Mathlib --no-build    # fails if any Mathlib file would be compiled
   ```

   If it fails, stop and tell the person instead of building. Never write
   into a shared package directory.
2. If the person gives you a prebuilt `.lake/build` for the commit you start
   from, use it: Lake rebuilds only what changed.
3. Build only your section's module and what it imports. The full catalogue
   belongs to the final checks.

**Machine load.** Lake has no jobs option. `LEAN_NUM_THREADS=N` caps both the
threads of each Lean process and the number of modules Lake builds at once,
and each process that imports Mathlib needs about 3 GB of memory. On a shared
machine, run one Lean command at a time and prefix each one:

```bash
LEAN_NUM_THREADS=1 nice -n 10 lake build OSR.Rubi.Section1_2_1_3
```

Running Lake commands one after another only keeps them from overlapping;
without `LEAN_NUM_THREADS`, each one still uses every core.

## Find the work

List the section's rules with each record's status per domain. The second
argument is the numbering, `release` or `4.16.1`: some section numbers exist
in both.

```bash
python3 - 1.2.1.3 release <<'EOF'
import json, sys
num, numbering = sys.argv[1], sys.argv[2]
d = json.load(open("site/data.json"))
L, secs = d["meta"]["labels"], d["sections"]
for r in d["rows"]:
    s = secs[r["s"]]
    if s["num"] != num or bool(s.get("old")) != (numbering == "4.16.1"):
        continue
    print(f"#{r['n']}  rule: ℝ {L[r['R']]}, ℂ {L[r['C']]}")
    for x in r.get("recs", []):
        ext = " (non-integer power extension)" if x.get("ext") else ""
        print(f"    {x['id']}{ext}: ℝ {L.get(x.get('R'), 'no record')}, ℂ {L.get(x.get('C'), 'no record')}")
EOF
```

A rule shows the status of its best record, and a refuted original shares
the row with its proved variant, so work from the record lines. Each id is a
catalogue entry (`integration.<id>`); grep `OSR` for it.

## Tasks, in priority order

1. **Proved for integer exponents only → fully proved.** A v1 proof reads
   powers only at integer exponents. Prove the record under the non-integer
   power extension `fractional_powers/1`, over ℝ and over ℂ:
   [Rules with non-integer powers](CONTRIBUTING.md#rules-with-non-integer-powers).
2. **Unproved → proved or refuted**, over ℝ or ℂ. Most unproved rules (2,655
   over ℝ) were stated by `scripts/state_rubi_rules.py` in
   `OSR/Rubi/Stated/`; see
   [Mechanically stated rules](CONTRIBUTING.md#mechanically-stated-rules). A
   rule with a `non-integer powers:` finding is proved under
   `fractional_powers/1`, never in v1. A `heuristic:` finding names a Rubi
   test left out of the statement: a counterexample must also pass it, or the
   pull request says that it does not. For other unproved domains (mostly ℂ),
   see [Proving an existing unproved rule](CONTRIBUTING.md#proving-an-existing-unproved-rule),
   and mind the branch cuts of `log`, powers, and the inverse functions.
3. **Refuted → a proved variant.** The refuted record stays refuted. Add a
   strengthened variant (the missing condition) or a corrected variant (a
   changed result) and prove it:
   [Adding a strengthened or corrected variant](CONTRIBUTING.md#adding-a-strengthened-or-corrected-variant).
   A rule you find false gets a counterexample:
   [Recording a counterexample](CONTRIBUTING.md#recording-a-counterexample).

Rules marked unsupported are out of scope: they use a function or Rubi
construct that OSR has no semantics for. Work on them only if the person asks
you to extend the format (the registry, then the generator; reviewed
separately).

If a proof does not go through, leave the record as it is and report it in
the pull request. Never weaken a statement to make it provable.

## Where files go

Your theorems go in one module, `OSR/Rubi/Section<digits>.lean`, namespace
`OSR.Rubi.Section<digits>` (for 1.2.1.3, `OSR/Rubi/Section1_2_1_3.lean`;
[theorem names](CONTRIBUTING.md#theorems)). It imports the modules that
declare the rules you prove. What your section adds to the catalogues goes in
a second new module, its **records module** `OSR/Records/Section<digits>.lean`,
namespace `OSR.Records.Section<digits>`
([Records modules](CONTRIBUTING.md#records-modules)). Add only new files:
never edit `OSR.lean`, `justfile`, `OSR/FractionalPower/Catalog.lean`, or the
catalogue of `OSR/Integration.lean`. Module lists are generated
(`scripts/aggregate.py`, run by every `just` recipe that builds), and Lake
builds every module under `OSR/`. Wiring depends on what your section contains:

- **Proofs under the extension only** (task 1, the usual case). Import
  `OSR.FractionalPower.Toolkit` in the section module. Don't define `entries`.
  In the records module, define `fractionalRecords` with one `Entry` per
  record, naming the rule where it is declared:

  ```lean
  def fractionalRecords : List Entry := [
    { rule := Lp44Algebra.r1213c9, ruleDecl := ``Lp44Algebra.r1213c9,
      proofs := [(.real, ``Rubi.Section1_2_1_3.r1213c9_holdsF_real),
        (.complex, ``Rubi.Section1_2_1_3.r1213c9_holdsF_complex)] }]
  ```

- **v1 proofs or counterexamples of mechanically stated rules.** Import the
  stated module (`OSR.Rubi.Stated.Section1_2_1_3`, same namespace; a section
  with Rubi 4.16.1 numbering has the suffix `List`). In the stated module,
  move the domain of the rule's entry from `unproved` to `proofs` or
  `counterexamples`, naming your theorem with a single backtick
  (`` (.real, `OSR.Rubi.Section1_2_1_3.rubi1213r88_real) ``), since the
  stated module cannot import yours. The export sees your module through
  the generated `OSR.Generated.All`. Edit nothing else in a stated module.
  This edit rebuilds the v1 catalogue and everything that imports it.
- **New variants.** Define `entries` and `entries_wellFormed` at the end of
  the section module, and in the records module `integrationEntries` and
  `integrationEntries_wellFormed` from them
  ([Records modules](CONTRIBUTING.md#records-modules)).

Never add to the core modules: `OSR/Registry.lean`, `OSR/Expr.lean`,
`OSR/Interp.lean`, `OSR/Rule.lean`, `OSR/LogicOps.lean`, `OSR/Semantics.lean`,
`OSR/Rewrite.lean`, `OSR/Catalog.lean`, `OSR/OMObject.lean`, `OSR/Decide.lean`,
or `OSR/Calculus.lean`. Anything public added there (a lemma, a definition, a
changed statement, or a changed body of an exposed definition) rebuilds about
1,500 modules. Put new shared lemmas and definitions in a new leaf module
imported only by their users; proofs and private helpers inside a core module
don't cascade. Expose a definition only when proofs in other modules must
unfold it ([New shared code goes in a new module, never in the
core](CONTRIBUTING.md#new-shared-code-goes-in-a-new-module-never-in-the-core)).

## Hard rules

- No `sorry`, `admit`, new `axiom`, or `native_decide`. Every theorem depends
  only on `propext`, `Classical.choice`, and `Quot.sound`.
- Never change an existing rule's statement: pattern, result, conditions,
  id, or `legacyId`. Never edit another rule's entry, theorems, or findings.
- Never state a rule by hand: unsupported rules need a registry change and a
  generator change first.
- Statuses may only move from unproved to proved or refuted, and from proved
  for integer exponents only to fully proved. New variants may be added.
- Never edit generated files: `STATUS.md`, `site/`, the rule lists in
  `data/`, the counts in `README.md`, `generated/`, and the declarations in
  `OSR/Rubi/Stated/`.

## Verify before the pull request

**Fast, while you work.** Run these after every change; they touch only your
module and what it imports.

| Command | Checks |
|---|---|
| `lake build OSR.Rubi.Section1_2_1_3` | your module |
| `just check-file OSR/Rubi/Section1_2_1_3.lean` | your module, elaborated by `lean` alone: no Lake replay (about 15 s), nothing written, so `lake build` it before the modules that import it (check-file builds an import first when its source is newer than its compiled file) |
| `lake env leanchecker OSR.Rubi.Section1_2_1_3` | kernel replay of your module (about 3 GB) |
| `lake build OSR.Records.Section1_2_1_3` | your records module |
| `lake env lean Axioms.lean` | the axioms of each new theorem, from a scratch file outside the repository that imports your module and has one `#print axioms <theorem>` per theorem |

**Once at the end.** `just verify-changed` checks your change against the
fork's `main`: it builds (Lake rebuilds only what your change touches, plus the
small generated catalogue and your records module's generated test), scans
the added lines for `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by`, `extern` and `unsafe`, exports with the type and axiom
audit of every record (catalogue sections unchanged since the last export,
such as every stated or records module you did not touch, come from the export
cache, `.lake/export-cache`; `--full-export` audits them all again), and validates the export. With `--replay` it also
replays your changed modules with `leanchecker` (`OSR_CHECK_JOBS=N` runs N at
once, about 3 GB each). It stops at the first failure. Reuse a prebuilt `.lake/build` where
you have one; from a cold start the build compiles the whole library.

| Command | Checks |
|---|---|
| `just verify-changed` | all of the above, against `sharom/main` (or the `main` of the remote that points at Sharom-Labs/OSR-Lean) |
| `just verify-changed <base>` | the same against another revision |
| `just verify-changed sharom/main --replay` | the same, plus the kernel replay of your changed modules |
| `just check` | kernel replay of every module: over 1,300 replays of about 3 GB each; run it only if the person asks |

The maintainer runs the full `just ci` before merging. Say in the pull
request which commands you did not run.

## The pull request description

1. The section and its numbering, and one line on what changed.
2. A table with one row per record you changed, with the status before and
   after per domain, using the labels above:

   | Rule | Record | ℝ before → after | ℂ before → after |
   |---|---|---|---|
   | 1.2.1.3 #9 | `release4173_1_2_1_3_r9` | proved for integer exponents only → fully proved | proved for integer exponents only → fully proved |

3. Each new theorem and its `#print axioms` result.
4. Each command above that you ran, with its result (passed, or the error),
   and those you did not run.
5. Records you attempted and left as they were, and why.
