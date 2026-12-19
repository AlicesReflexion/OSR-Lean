# Instructions for coding agents

Contributions to OSR-Lean are written by coding agents and directed by a
person who has claimed one Rubi section on its chapter's tracking issue. You
work on that section only. [CONTRIBUTING.md](CONTRIBUTING.md) has the
conventions and how-tos, and [docs/worked-example.md](docs/worked-example.md)
shows them in real files; this file is the order of work and the rules.

## Setup

```bash
lake exe cache get        # prebuilt Mathlib; never build Mathlib from source
lake build OSR.Integration
```

- If `lake` starts compiling Mathlib files, stop it: the cache did not
  apply. Run `lake exe cache get` again.
- Run one Lean command at a time (`lake build`, `lake env lean`,
  `lake env leanchecker`). Each process that imports Mathlib needs about 3 GB
  of memory.

## Find the work

List the section's rules and their statuses (here section 7.1.1):

```bash
python3 - 7.1.1 <<'EOF'
import json, sys
d = json.load(open("site/data.json"))
labels, secs, last = d["meta"]["labels"], d["sections"], None
for r in d["rows"]:
    s = secs[r["s"]]
    if s["num"] != sys.argv[1]:
        continue
    if r["s"] != last:
        last = r["s"]
        print(s["num"], s["title"], "(Rubi 4.16.1 numbering)" if s.get("old") else "")
    print(f"  #{r['n']}  ℝ {labels[r['R']]}  |  ℂ {labels[r['C']]}  |",
          " ".join(x["id"] for x in r.get("recs", [])))
EOF
```

The record ids name the catalogue entries (`integration.<id>`); grep `OSR`
for them to find the statements and proofs.

## Tasks, in priority order

1. **Proved for integer exponents only → fully proved.** A v1 proof reads
   powers only at integer exponents. Prove the rule under the non-integer
   power extension `fractional_powers/1`, over ℝ and over ℂ:
   [Rules with non-integer powers](CONTRIBUTING.md#rules-with-non-integer-powers).
2. **Unproved over ℂ → proved or refuted.**
   [Proving an existing unproved rule](CONTRIBUTING.md#proving-an-existing-unproved-rule);
   mind the branch cuts of `log`, powers, and the inverse functions.
3. **Refuted → a proved variant.** A refuted rule stays refuted. Add a
   strengthened variant (the missing condition) or a corrected variant (a
   changed result) and prove it:
   [Adding a strengthened or corrected variant](CONTRIBUTING.md#adding-a-strengthened-or-corrected-variant).
   A rule you find false over ℂ gets a counterexample:
   [Recording a counterexample](CONTRIBUTING.md#recording-a-counterexample).
4. **Unproved, stated mechanically → proved or refuted.** Most unproved rules
   were stated by `scripts/state_rubi_rules.py` in
   `OSR/Rubi/Stated/Section<digits>.lean`; their first finding says so, and
   the others say how each Rubi construct was read
   ([Mechanically stated rules](CONTRIBUTING.md#mechanically-stated-rules)).
   A rule with a `non-integer powers:` finding is proved under
   `fractional_powers/1`, never in v1. A `heuristic:` finding names a Rubi
   test left out of the statement: a counterexample must also pass it, or say
   in the pull request that it does not.

Skip rules marked unsupported: they use a function or a Rubi construct OSR
has no semantics for, and need a registry change first.

If a proof does not go through, leave the rule as it is and report it in the
pull request. Never weaken a statement to make it provable.

## Where files go

- Proofs: the section module `OSR/Rubi/Section<digits>.lean` (for 7.1.1,
  `OSR/Rubi/Section7_1_1.lean`). If it does not exist, create and wire it:
  [Where files go](CONTRIBUTING.md#where-files-go). Theorem names:
  [Theorems](CONTRIBUTING.md#theorems).
- Proofs under the extension: one `Entry` per rule in
  `OSR/FractionalPower/Catalog.lean`.
- A newly proved or refuted domain: the rule's existing `CEntry` in
  `OSR/Integration.lean`, as the how-to says. For a mechanically stated rule,
  the entry is in `statedEntries` of its `OSR/Rubi/Stated/Section<digits>.lean`;
  that module cannot import your proofs, so name the theorem with a single
  backtick (`` (.real, `OSR.Rubi.Section7_1_1.r711r3_real) ``) and move the
  domain out of `unproved`. The export audit checks that the name exists and
  has the right type. Edit nothing else in a stated module.

## Hard rules

- No `sorry`, `admit`, new `axiom`, or `native_decide`. Every theorem depends
  only on `propext`, `Classical.choice`, and `Quot.sound`.
- Never change an existing rule's statement: pattern, result, conditions,
  id, or `legacyId`. Never edit another rule's entry, theorems, or findings.
- Never state a rule by hand that is not stated: rules marked unsupported
  need a registry change and a generator change first.
- Statuses may only move from unproved to proved or refuted, and from proved
  for integer exponents only to fully proved. New variants may be added.
- Never edit generated files: `STATUS.md`, `site/`, the rule lists in
  `data/`, the counts in `README.md`, and `generated/`.

## Verify before the pull request

Run these, one at a time, from the repository root:

| Command | What it checks | Cost |
|---|---|---|
| `lake build OSR.Rubi.Section7_1_1` | your module | your module and what it imports |
| `lake build OSR.Integration` | the catalogue with your entries | every catalogue module; long on the first build |
| `lake build OSR.FractionalPower.Catalog` | extension entries (task 1 only) | the extension modules |
| `just test` | the test library (`OSRTest`) | builds the tests and what they import |
| `lake env leanchecker OSR.Rubi.Section7_1_1` | kernel replay of your module | about 3 GB |
| `#print axioms <theorem>` | the axioms of each new theorem | one `lake env lean` on a scratch file outside the repository |
| `just check` | kernel replay of every module | over 900 replays of about 3 GB each, one at a time; run it only if the person asks |
| `just export /tmp/osr-export` | the export audit: each theorem's type and axioms | needs the whole library built (`just build`) |

The maintainer runs the full `just ci` before merging. Say in the pull
request which of the last two you did not run.

## The pull request description

1. The section, and one line on what changed.
2. A table with one row per rule you changed, with the status before and
   after per domain, using the labels above:

   | Rule | Record | ℝ before → after | ℂ before → after |
   |---|---|---|---|
   | 7.1.1 #3 | `rubi_7_1_1_r3` | proved for integer exponents only → fully proved | unproved → refuted |

3. Each new theorem and its `#print axioms` result.
4. Each command above that you ran, with its result (passed, or the error),
   and those you did not run.
5. Rules you attempted and left as they were, and why.
