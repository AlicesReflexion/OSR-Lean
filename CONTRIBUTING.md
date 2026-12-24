# Contributing to OSR-Lean

OSR-Lean states the integration rules of Rubi, the rule-based integrator, as
data, and proves or refutes each one in Lean 4 with Mathlib, over ℝ and over
ℂ. Thousands of rules are stated but not yet proved. Each one is a small,
self-contained theorem, and many people can work at once without getting in
each other's way. You can prove one rule, or a few dozen.

Most contributions are written by a coding agent that a person directs. If
you use one, point it at [AGENTS.md](AGENTS.md); it is the order of work and
the fast inner loop. This file is the reference both of you can rely on.

- [Work board](https://sharom-labs.github.io/OSR-Lean/work/): every unit of
  work, its open rules, their difficulty, and who holds it.
- [Good first proofs](https://sharom-labs.github.io/OSR-Lean/work/good-first-proofs.html):
  easy rules with a close proved rule to copy from.
- [Status page](https://sharom-labs.github.io/OSR-Lean/): every rule, its
  status, and its Lean theorems. [STATUS.md](STATUS.md) has the counts.

Pull requests target `main`.

## Start in ten minutes

1. Install [elan](https://github.com/leanprover/elan) (it reads
   `lean-toolchain` and installs the right Lean) and
   [just](https://github.com/casey/just).
2. Clone and fetch Mathlib's prebuilt cache. Never build Mathlib from source.

   ```bash
   git clone https://github.com/Sharom-Labs/OSR-Lean.git
   cd OSR-Lean
   lake exe cache get
   lake build Mathlib --no-build    # fails if any Mathlib file would be compiled
   ```

   If the second command fails, run `lake exe cache get` again.
3. Build the unit you will work on, for example `lake build
   OSR.Rubi.C7.S7_1_1.Proofs`. The first build compiles the OSR modules it
   imports, and later builds rebuild only what changed. If a maintainer
   offers a prebuilt `.lake/build` for the current `main`, unpack it first,
   and the first build takes seconds.
4. Optional, and strongly recommended: install the resident checker, which
   re-checks a one-theorem file in about 0.3 s instead of about 15 s.

   ```bash
   git clone https://github.com/Sharom-Labs/Angreal.git
   (cd Angreal && just build-checker)
   export ANGREAL_CHECK=$PWD/Angreal/checker/.lake/build/bin/angreal-check
   ```

## Claim a unit

The unit of work is one **proofs module**: up to 25 consecutive rules of one
Rubi section, in one file, `OSR/Rubi/C<chapter>/S<section>/Proofs<k>.lean`
(a section of 25 rules or fewer has a single `Proofs.lean`, and a unit whose
proofs are slow to check is split again: `Proofs5_1`, `Proofs5_2`, …). A unit is
named without its `OSR/Rubi/` prefix: `C1.S1_1_1_2.Proofs2`.

Every rule's proofs live in exactly one unit, and only the holder of a unit
edits its file, so two contributors never edit the same file.

1. Pick a unit on the [work board](https://sharom-labs.github.io/OSR-Lean/work/)
   that nobody holds. Each unit's page lists its open rules, easiest first.
2. Open a [claim issue](https://github.com/Sharom-Labs/OSR-Lean/issues/new?template=claim-unit.yml)
   whose title names the unit: `Claim C1.S1_1_1_2.Proofs2`. The first
   open claim for a unit wins. A maintainer confirms it on the issue, usually
   within a day, and the board shows your handle.
3. Open a draft pull request within 3 days, even if it proves one rule.
   Name the unit in its title.
4. A claim lapses after 14 days without activity on its pull request, and the
   unit is open again. Close your claim issue to give a unit back early.
5. Hold one unit until your first pull request is merged, and up to three
   after that.

You need not finish a unit: prove what you can, and say in the pull request
which rules you left open and why. Your claim ends when the pull request is
merged; claim the unit again to continue.

## The files of a section

```
OSR/Rubi/C<chapter>/S<section>/Stated.lean        generated: the rules, as data      (never edit)
OSR/Rubi/C<chapter>/S<section>/Stated2.lean       generated: rules stated later      (never edit)
OSR/Rubi/C<chapter>/S<section>/Proofs<k>.lean     proofs of the unit's rules          (the holder edits)
OSR/Rubi/C<chapter>/S<section>/Lemmas.lean        helpers shared by the section       (maintainers)
OSR/Rubi/C<chapter>/S<section>/Lemmas/<Name>.lean new shared helpers                  (anyone adds)
OSR/Rubi/C<chapter>/NoInstance.lean               rules without an instance, proved   (with data/no-instance.tsv)
data/no-common-domain.tsv                         rules whose two sides never both have a value, proved
OSR/Toolkit/<Concept>.lean                        general toolkits                    (anyone adds new ones)
OSR/Heads/<Name>.lean                             meanings of functions and helpers   (reviewed separately)
```

A unit's module imports the statement module of its rules, `Stated` or
`Stated2`. A new unit starts as a module with these imports and no proofs: add
yours to it.

A section whose number Rubi 4.16.1 uses for other rules than the release has a
second directory with the suffix `List` (`S7_3_3List`).

[`data/layout-v2.tsv`](data/layout-v2.tsv) lists, for every rule, its id,
its section, its stated module, its proofs module (the unit), its
declaration, and the theorem names that count as its proofs.

Helpers that only your proofs use stay in your `Proofs<k>.lean`, as
`private` theorems. A helper that other units would use goes in a **new**
file `OSR/Rubi/C<n>/S<section>/Lemmas/<Name>.lean` (or
`OSR/Toolkit/<Name>.lean` if it is not about one section); adding a file never
conflicts with anyone. Name the file by its subject, say in one line at its top what it is about,
and look in the [list of shared lemmas](docs/shared-lemmas.md) first. Don't import the `Stated` or
`Proofs` module of another section: `just check-mine` stops there
([where a shared lemma goes](docs/core-v2.md#where-a-shared-lemma-goes)). Never edit `Stated.lean`, `Stated2.lean`, `Lemmas.lean`, an existing
toolkit, `OSR/Heads/`, or the core modules: everything that imports them
rebuilds (for the core, the whole library of about 600 modules), and
other contributors' open work would conflict.

## Names

Everything is named from the Rubi locator. For rule 5 of section 1.1.1.2
(release numbering), in namespace `OSR.Rubi.S1_1_1_2`:

| What | Name | Type |
|---|---|---|
| The rule (generated) | `rule5` | `CRule` |
| Proof over ℝ / ℂ | `rule5_real`, `rule5_complex` | `rule5.Holds .real` |
| Proof with non-integer powers | `rule5_fractional_real`, `rule5_fractional_complex` | `rule5.HoldsF .real` |
| Proof of a rule with open heads | `rule5_v2_real`, `rule5_v2_complex` | `CRule.HoldsX rule5.heads rule5 .real` |
| The same with non-integer powers | `rule5_v2fractional_real`, `rule5_v2fractional_complex` | `CRule.HoldsFX rule5.heads rule5 .real` |
| Counterexample | `rule5_counterexample_real`, `rule5_fractional_counterexample_real`, … | `¬ rule5.Holds .real`, … |
| Strengthened variant | `rule5_nondegenerate` (id `…_r5_nondegenerate`) | `CRule` |
| Corrected variant | `rule5_corrected` (id `…_r5_corrected`) | `CRule` |

Rules numbered by the later rule list instead of the release are
`listRule<n>`, the same way. The theorem names are the contract: the exporter
finds a proof by its name, checks that its type is exactly the statement in
the table, and checks that it is declared in the rule's unit. A proof or a
counterexample needs no entry anywhere; only a new variant does (step 4 of the
[worked example](#worked-example-rubi-711-ab-arcsinhc-xn)). A theorem with a
misspelled name is not found, and the rule stays unproved.
`just scratch RULE` writes the right name and statement for you.

## Which statement to prove

| The rule | Prove |
|---|---|
| uses only the original symbols, and its exponents are integers (constants, or forced by conditions such as `IGtQ[m, 0]`) | `Holds` |
| has a symbolic or fractional exponent, such as `(a+b x)^m` with `m` free | `HoldsF` (`fractional_powers/1`): a `Holds` proof says nothing about `m = 1/2` and counts as "proved for integer exponents only" |
| uses an open head (a polynomial `Px`, `PolynomialQuotient`, `F[…]` of `x`, the imaginary unit, …) | `HoldsX` (or `HoldsFX` for symbolic exponents) |

The work list says which for each rule. A `HoldsX` proof starts with
`intro E hE` and `osr_heads`, which turns each head into its meaning
(`OSR/Heads/<Name>.lean`), and then goes on like a `Holds` proof.

## Worked example: Rubi 7.1.1, (a+b arcsinh(c x))^n

Section 7.1.1 has three rules, so its unit is the whole section,
`C7.S7_1_1.Proofs` (file `OSR/Rubi/C7/S7_1_1/Proofs.lean`).

**The rule.** Rule 1 reads `∫(a + b arcsinh(c x))^n dx = x (a + b
arcsinh(c x))^n − b c n ∫x (a + b arcsinh(c x))^(n−1)/√(1 + c² x²) dx` when
`n > 0`. `Stated.lean` declares it as `OSR.Rubi.S7_1_1.rule1`: its integrand,
result, the residual integral `I1`, and the condition, transcribed from Rubi
without simplification. Read it, but don't edit it.

**1. Scratch file.**

```bash
just scratch integration.rubi_7_1_1_r1 real     # writes .scratch/rule1_real.lean
just check-file .scratch/rule1_real.lean --resident
```

The first check fails and prints the goal. `rule1.Holds .real` unfolds to
`AntiderivRecHolds`: where the integrand is defined near `t` and the
conditions hold, the residual integrand and the result are defined near `t`,
and the result's derivative is the integrand, for every antiderivative `Φ`
of the residual integrand.

**2. Prove it.** Copy the shape of the closest proved rule that the work list
names, then iterate on the scratch file:

```lean
theorem rule1_real : rule1.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule1.conditions rule1.body rule1.result rule1.integrals
  intro env hc t hF
  -- n is an integer kn: v1 reads powers at integer exponents only
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule1, Defined, eval, Interp.real, hk_n] at h
  have hn0 : 0 < kn := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule1])
    …
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · … -- the residual integrand is defined near t
  · … -- the result is defined near t
  · … -- the derivative: product rule, chain rule through Real.arsinh, then field_simp; ring
```

Here `n` is symbolic, so this proof covers integer `n` only. The full
proof is `rule1_fractional_real : rule1.HoldsF .real`, with the same
structure and the power lemmas of `OSR/FractionalPower/Toolkit.lean`.

**3. A counterexample.** Rule 2 divides by `b c (n + 1)`, and its conditions
allow `b = 0`. It is false as transcribed. Keep it, and refute it:

```lean
/-- counterexample: at a = 1, n = -3 and the other metavariables 0 the
conditions hold and the integrand is defined everywhere, but the result is not
defined at x = 1. -/
theorem rule2_counterexample_real : ¬ rule2.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule2.conditions rule2.body rule2.result rule2.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "n" then -3 else if s = "a" then 1 else 0) (1 : ℝ) …
```

The docstring is the finding that the status page shows, and it is required.
It names the witness and what goes wrong. `OSR/Calculus.lean` has the
whole family: `not_antiderivHoldsUnder`, `not_antiderivRecHolds_result`,
`not_antiderivRecHolds_integrand`, and the `Subst` forms.

**4. A strengthened variant.** Three additions:

- In the unit, declare `rule2_nondegenerate`: a copy of `rule2` with the
  missing condition `b c (n + 1) ≠ 0` appended, the id
  `integration.rubi_7_1_1_r2_nondegenerate`, and the same `legacyId`.
- In [`data/layout-v2.tsv`](data/layout-v2.tsv), below the parent's row, add a
  copy of that row with the new id, declaration, and theorem names.
- In [`data/rule-notes.tsv`](data/rule-notes.tsv), next to another rule of the
  section, add a line: the id, a tab, and a note that says what was added and
  names the parent, which stays refuted. For example: `strengthened: the
  condition b*c*(n + 1) ≠ 0 is appended. It excludes the degenerate case of the
  counterexample to integration.rubi_7_1_1_r2, which stays refuted.`

Add lines only: `just scope` refuses any change to an existing line of the two
data files. Then prove `rule2_nondegenerate_real` like any rule. A corrected
variant (`_corrected`, note starting `corrected:`) changes the result instead.

**5. Paste and check once.** Move the finished theorems from the scratch
files into `OSR/Rubi/C7/S7_1_1/Proofs.lean`, then:

```bash
just check-file OSR/Rubi/C7/S7_1_1/Proofs.lean --resident
just check-mine                # build only your modules; says how many old proofs your change rechecks
just verify-changed            # before the pull request: build, scan, and the export audit that finds your theorems by name
```

## Soundness rules

A proof of the wrong statement is worse than no proof. These are hard rules:

- No `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `implemented_by`,
  `extern`, `unsafe`, `macro`, `elab`, or `#eval`. Every theorem depends only on
  `propext`, `Classical.choice`, and `Quot.sound`. The resident checker and the
  export audit enforce it.
- Never change a rule's statement: pattern, result, conditions, id, or
  `legacyId`, in `Stated.lean`, `Stated2.lean`, or anywhere. If a rule is false, refute it and
  add a variant. If the transcription is wrong, open a
  [rule problem](https://github.com/Sharom-Labs/OSR-Lean/issues/new?template=rule-problem.yml).
  Only the conditions can change: a theorem should say exactly when the formula holds, and
  RUBI's tests often only choose between rules. `data/condition-ranges.tsv` lists the rules
  whose statement has other conditions than RUBI's tests, or whose range was examined, and
  `python3 scripts/state_rubi_rules.py --write` brings the statement and its note in step.
  A condition of the statement that does not follow from RUBI's tests needs a row `added` there; the
  status page then counts the rule as proved only with an extra condition. Never call a range
  `exact` if `scripts/check_ranges.py` finds no sample outside it.
- No vacuous proofs. A proof that works because the hypotheses can never hold
  proves nothing. Examples are a variant whose added condition contradicts the
  others, or a v1 proof of a rule whose conditions no integer exponent meets
  (prove it under `HoldsF` instead). Reviewers check every variant's
  conditions for satisfiability. If your proof never uses the integrand's
  definedness or the derivative, look again.
- Don't state rules by hand. A rule the generator cannot state needs a head
  (`OSR/Heads/`) or a generator change, which is reviewed separately: say so on
  an issue.
- Don't raise `maxHeartbeats` above 400000, and don't set `maxRecDepth`. A
  proof that needs more is too slow for everyone who builds the library;
  split it instead.

## Definition of done

A pull request is ready for review when:

1. It edits only files of units you hold, plus new `Lemmas/<Name>.lean` or
   `OSR/Toolkit/<Name>.lean` files, and the rows and notes of new variants. `just scope YOUR_HANDLE` checks this.
2. `just verify-changed` passes. It builds what changed, scans the added
   lines, and runs the export audit, which finds each new theorem by name in
   its unit and checks its type and axioms.
3. Statuses only move forward: unproved becomes proved or refuted, "integer
   exponents only" becomes fully proved, and variants are added.
4. The description lists each rule with its status before and after, per
   domain, each new theorem with its `#print axioms`, the commands you ran,
   and the rules you tried and left open, with the reason.
5. No commit lists Claude, or any other AI tool, as a co-author. You are the
   author of what you submit, whether or not a tool helped you write it. Claude
   Code adds a `Co-Authored-By: Claude …` line on its own; to turn that off, put
   `"attribution": {"commit": "", "pr": ""}` in `~/.claude/settings.json`.

## What reviewers check

The Lean kernel checks the proofs. Reviewers check what the kernel cannot:

- **Scope:** only the claimed units' files changed; no build files, scripts,
  core, heads, or generated files.
- **Statements:** no existing rule changed; each variant keeps the parent's
  `legacyId`, appends conditions (strengthened) or changes the result
  (corrected), and has satisfiable conditions and an honest finding.
- **Counterexamples:** the docstring names the witness, and if the rule has
  a `heuristic:` or `syntactic:` finding, says whether the witness also passes
  Rubi's test.
- **Cost:** no proof that takes more than a few seconds to elaborate where a
  faster one is easy, and no imports of aggregate modules (`OSR.Integration`,
  `OSR.Generated.All`).
- **The audit:** the export finds every new theorem by name, in its home
  unit, with the expected type and only the standard axioms.

A pull request written before core v2 (section modules
`OSR/Rubi/Section<…>.lean`) can still be merged; a maintainer ports it.

Maintainers verify on their own machine. Small pull requests are verified
together in batches, and you will see the result on your pull request,
usually within a day.

## Questions and problems

- Questions: open a [question](https://github.com/Sharom-Labs/OSR-Lean/issues/new?template=question.yml).
- A rule looks wrong (transcription, finding, status, or interpretation): open a
  [rule problem](https://github.com/Sharom-Labs/OSR-Lean/issues/new?template=rule-problem.yml).
- Background: [docs/integration.md](docs/integration.md) (the statement
  forms), [docs/fork-changes.md](docs/fork-changes.md) (findings and the
  non-integer power extension), and [docs/trust-model.md](docs/trust-model.md)
  (what a proof here means).

## License

OSR-Lean is MIT-licensed ([LICENSE.md](LICENSE.md)). By contributing, you
agree that your contribution is licensed the same way.
