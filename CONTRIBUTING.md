# Contributing to OSR-Lean

OSR-Lean states Rubi's integration rules as data and proves or refutes each
one in Lean 4 with Mathlib, over ℝ and over ℂ. Rubi has over 8,000 rules.
Every rule OSR can express is now stated in Lean: the ones not stated by hand
were generated from Rubi's rule data by `scripts/state_rubi_rules.py`, and the
rest are marked unsupported because they use a function or a Rubi construct
OSR has no semantics for. The open work is proving and refuting: extending
proofs that cover integer exponents only to every exponent, proving the
generated statements (all unproved), proving rules over ℂ, and correcting
refuted ones. Help is welcome, whether you prove one rule or a whole section.

Contributions are expected to be written by an AI coding agent that you
direct; nobody needs to write Lean by hand. Your agent follows
[AGENTS.md](AGENTS.md), and the rest of this file is the reference it links
to.

- [Status page](https://sharom-labs.github.io/OSR-Lean/): every rule, its
  status, and its Lean theorems.
- [STATUS.md](STATUS.md): the same counts per chapter and section.
- [Tracking issues](https://github.com/Sharom-Labs/OSR-Lean/issues?q=label%3Atracking):
  one per chapter, with a checklist of its sections.
- [Worked example](docs/worked-example.md): section 7.1.1 from the rule data
  to the catalogue entries.

Pull requests target the `main` branch.

## Working with an agent

What you do yourself:

1. Pick a section with open work on the [status page](https://sharom-labs.github.io/OSR-Lean/),
   preferably one with rules proved for integer exponents only, and claim it
   on the chapter's tracking issue ([below](#the-unit-of-work-one-section)).
2. Point your agent at [AGENTS.md](AGENTS.md) with the section number, for
   example: "Follow AGENTS.md for section 7.1.1."
3. Read the status table the agent writes: each rule's status before and
   after, per domain. Check in the diff that no existing rule's statement or
   conditions changed and that no generated file was edited.
4. Open the draft pull request with the agent's description.

You need not check the proofs yourself: the Lean kernel does, and the
maintainer replays them before merging. You are responsible for the
statements. A pull request must not weaken or alter an existing rule; a proof
of the wrong statement is worse than none.

## What to work on

Each rule has one status per domain. What helps depends on the status, most
valuable first:

| Status | What to do |
|---|---|
| Proved for integer exponents only | The most valuable open work. OSR v1 reads a power only at integer exponents, so a v1 proof of a rule with a symbolic exponent, such as (a+b x)^m, says nothing about m = 1/2 unless the rule's conditions force the exponent to be an integer. Prove the rule under the non-integer power extension `fractional_powers/1` ([below](#rules-with-non-integer-powers)); it then counts as fully proved. |
| Unproved | Stated, with no proof or refutation yet; most were stated mechanically (`OSR/Rubi/Stated/`). Prove the rule, or refute it with a counterexample, over ℝ and, if you can, over ℂ. A rule with a `non-integer powers:` finding has no meaningful v1 proof: prove it under `fractional_powers/1` ([below](#rules-with-non-integer-powers)). |
| Unsupported | The rule uses a function (an elliptic integral, `Erf`, a polylogarithm, …), the imaginary unit, or a Rubi construct (`IntPart`, `Coeff`, a wildcard for a function of `x`, …) that OSR has no semantics for; the status page names it. It needs a registry change first: say so on the tracking issue. Over ℂ, unsupported can also mean that one symbol of a stated rule has no complex interpretation yet. |
| Unproved (ℂ) | Prove or refute the rule, or its variant, over ℂ. Mind the branch cuts of `log`, powers, and the inverse functions. |
| Refuted | The rule as transcribed is false. Keep it, and add a strengthened variant with the missing side condition (or a corrected variant if the result itself must change), and prove the variant. |

Unsupported rules use Rubi helpers or functions (`IntPart`, `Coefficient`,
`Erf`, …) that have no symbol in the registry (`OSR/Semantics.lean`). If a rule
needs a new symbol, say so on the tracking issue before you start; registry
changes are reviewed separately. Please don't state rules by hand that the
generator marks unsupported: extend the registry, then the generator.

Some rules are stated from the Rubi 4.17.3.0 release, under ids starting with
`integration.release4173_`. When such a release entry states a rule of the
list, it counts for that rule.

### Mechanically stated rules

`OSR/Rubi/Stated/Section<…>.lean` holds the rules stated by
`scripts/state_rubi_rules.py`, in the namespace of their section
(`OSR.Rubi.Section<…>`), with the declaration names, ids and legacy ids of the
tables below. Their findings say how each Rubi construct was read
([docs/fork-changes.md](docs/fork-changes.md#mechanically-stated-rules));
a `heuristic:` finding quotes a Rubi test that has no fixed mathematical meaning
and was left out of the statement, so a counterexample refutes the rule as Rubi
applies it only if it also passes that test. To prove or refute one, put the
theorem in your section module (`OSR/Rubi/Section<…>.lean`, the same
namespace), which imports the stated one; move the domain of the rule's entry
in the stated module from `unproved` to `proofs` or `counterexamples`, naming
the theorem with a single backtick because the stated module cannot import
yours. The export imports every module (`OSR.Generated.All`, generated), so
your module needs no import line elsewhere. Don't edit the rule's declaration; when the generator is run
again it keeps each entry's `proofs`, `unproved` and `counterexamples`.

## The unit of work: one section

You claim one Rubi section at a time, such as
`7.1.1 (a+b arcsinh(c x))^n`. The section's rules are its rows on the status
page: the rules of the Rubi 4.17.3.0 release
([`data/rubi-release-rules.tsv`](data/rubi-release-rules.tsv)) and of the
later rule list. Sections follow the Rubi 4.17.3.0 release, and each rule is in exactly
one section, even when [`data/rubi-rules.tsv`](data/rubi-rules.tsv) lists it
in two sections or under two numbers; the page shows a rule's other locators
after "also", as in "also 4.16.1 §9.1 #3". A section marked Rubi 4.16.1
numbering holds rules that the release lacks.

1. Comment on the chapter's tracking issue with the section's number and title.
   A maintainer records the claim in [`data/claims.tsv`](data/claims.tsv), which
   ticks the section in the issue and adds your handle. Maintainers claim
   their own work the same way.
2. Open a draft pull request within 3 days, even if it only proves one rule.
3. A claim lapses after 14 days without commits, and the section is open again.
4. Please take one section at a time until your first pull request is merged.

You need not finish a section in one pull request. Say in the pull request
which rules it covers; the section stays claimed while you continue.

## Setup

1. Install [elan](https://github.com/leanprover/elan), the Lean toolchain
   manager, and [just](https://github.com/casey/just). elan reads
   `lean-toolchain` and installs Lean v4.36.0 on first use.
2. Clone the repository and fetch Mathlib (pinned to `fc4f59e` in
   `lake-manifest.json`) with its prebuilt cache:

   ```bash
   git clone https://github.com/Sharom-Labs/OSR-Lean.git
   cd OSR-Lean
   lake exe cache get      # or: just setup
   ```

   Do not build Mathlib from source; if `lake` starts compiling Mathlib files,
   the cache did not apply. Run `lake exe cache get` again.
3. Build one module and what it imports:

   ```bash
   lake build OSR.IntegrationRec152
   ```

   The first build of the OSR modules a module depends on takes a while. Each
   Lean process that imports Mathlib needs a few GB of memory.

### Checking one file

`just check-file FILE` elaborates one file with `lean` directly, after
building its stale imports. Most of its time is loading Mathlib and the OSR
modules the file imports, every run.

`just check-file FILE --resident` keeps those imports loaded between runs:
the first run for a header imports them (several seconds), and later runs of
any file with the same imports take about half a second. It is also
stricter than `lean`: it re-checks every declaration the file adds in the
kernel, and fails if one uses `sorry`, `native_decide` or a new axiom. Add
`--lenient` to fail only where `lean` would, with the rest as warnings. A
background process holds the imports (about 3 GB) until two hours pass
without a check (`OSR_RESIDENT_IDLE` seconds), or until
`just check-file --stop`. Changing the imports, or rebuilding an imported
module, loads them anew; the server's log is `.lake/resident-check.log`.

`--resident` is optional and needs `angreal-check` from
[Angreal](https://github.com/Sharom-Labs/Angreal), which OSR does not depend
on otherwise. Build it at the Lean version of this repository (it needs Lean
alone, not Mathlib):

```bash
git clone https://github.com/Sharom-Labs/Angreal.git
cd Angreal && just build-checker     # or: lake -d checker build
```

Then put Angreal's `checker/.lake/build/bin` on `PATH`, or set
`ANGREAL_CHECK` to the executable. Without it, `--resident` says so and
stops; plain `check-file` needs nothing more. To make the checker wait for
memory before it starts, set `OSR_LEAN_LAUNCHER` to a command prefix that
does (`one-lean --admit-only` is used when `one-lean` is on `PATH`).

## Conventions

The [worked example](docs/worked-example.md) shows each of these in real files.
The statement of an integration rule, and of rules with residual integrals,
is explained in [docs/integration.md](docs/integration.md#statement).

### New shared code goes in a new module, never in the core

Eleven core modules are imported, directly or not, by almost every module of
the library: `OSR/Registry.lean`, `OSR/Expr.lean`, `OSR/Interp.lean`, `OSR/Rule.lean`,
`OSR/LogicOps.lean`, `OSR/Semantics.lean`, `OSR/Rewrite.lean`, `OSR/Catalog.lean`,
`OSR/OMObject.lean`, `OSR/Decide.lean`, and `OSR/Calculus.lean`.

- New shared lemmas and definitions go in a new leaf module, imported only by
  the modules that use them (Lake builds every module under `OSR/`, so it
  needs no import line elsewhere). Never add them to a core module.
- Anything public added to a core module rebuilds about 1,500 modules: a new
  lemma or definition, a changed statement, or a changed body of an exposed
  definition.
- Proofs and private helpers inside a core module don't cascade: changing
  them leaves the modules that import it up to date.
- Expose a definition only when proofs in other modules must unfold it. The
  core modules start with `@[expose] public section`; mark a definition that
  no proof elsewhere unfolds `@[no_expose]`, so that editing its body rebuilds
  only its own module.

### Where files go

Put the new declarations and proofs for a section in one module named after
it: `OSR/Rubi/Section7_1_1.lean`, namespace `OSR.Rubi.Section7_1_1`. Start it
like the existing modules (`OSR/IntegrationRec239.lean` is a good template):

```lean
module

public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance

@[expose] public section

/-! # RUBI 7.1.1 (a+b arcsinh(c x))^n

What is proved, refuted, and left open, rule by rule. -/

namespace OSR.Rubi.Section7_1_1
open OSR OSR.Calculus OSR.IntegrationFindings Filter Topology
open OSR.IntegrationNum1.Helpers (migrated)
```

Some rules of your section may already be stated in older modules (search
for the `legacyId`, below). Import that module and reuse its declaration;
never declare the same rule twice.

What the section adds to the catalogues goes in its records module (next
section). If it adds v1 entries (new variants), define `entries : List CEntry`
and `entries_wellFormed` at the end of the section module, as
[`OSR/Rubi/Section1_1_3_4.lean`](OSR/Rubi/Section1_1_3_4.lean) does, and list
them in the records module.

### Records modules

A pull request that adds a section adds only new files. Its records go in
`OSR/Records/Section7_1_1.lean`, namespace `OSR.Records.Section7_1_1`, which
defines either or both of:

- `fractionalRecords : List Entry`, the section's records under
  `fractional_powers/1` (see [Rules with non-integer powers](#rules-with-non-integer-powers)
  below);
- `integrationEntries : List CEntry`, the section's new v1 entries, with
  `integrationEntries_wellFormed`.

```lean
module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section7_1_1

@[expose] public section

/-! # Records of RUBI 7.1.1 (a+b arcsinh(c x))^n -/

namespace OSR.Records.Section7_1_1

open OSR OSR.Calculus OSR.FractionalPower

def integrationEntries : List CEntry := Rubi.Section7_1_1.entries

theorem integrationEntries_wellFormed : ∀ e ∈ integrationEntries,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then e.rule.recOk
      else e.rule.wellFormed) = true :=
  Rubi.Section7_1_1.entries_wellFormed

def fractionalRecords : List Entry := [
  { rule := Rubi.Section7_1_1.rubi711r1, ruleDecl := ``Rubi.Section7_1_1.rubi711r1,
    proofs := [(.real, ``Rubi.Section7_1_1.rubi711r1_holdsF_real)] }]

end OSR.Records.Section7_1_1
```

A list literal of more than about 100 records exceeds Lean's recursion depth:
split a longer list into parts and join them with `++`.

Don't edit `OSR.lean`, `justfile`, `OSR/FractionalPower/Catalog.lean`, or the
catalogue of `OSR/Integration.lean`: `scripts/aggregate.py` (run by `just gen`
and by every `just` recipe that builds) writes, from the files on disk and
ignored by git,

- `OSR/Generated/Catalogue.lean`: `OSR.Catalogue.integration` and
  `OSR.Catalogue.fractional`, the lists of `OSR/Integration.lean` and
  `OSR/FractionalPower/Catalog.lean` followed by those of every records
  module in name order; the export reads these;
- `OSR/Generated/All.lean`, which imports every module, for the export;
- `OSRTest/Generated/Records/Section7_1_1.lean`, the checks of
  [`OSRTest/RecordChecks.lean`](OSRTest/RecordChecks.lean) on your lists.

Lake builds every module under `OSR/` without a list (`globs` in
`lakefile.toml`). Adding a section therefore recompiles only its own modules,
its records module and generated test, and the small generated catalogue;
two pull requests that add different sections never conflict.

For a section marked Rubi 4.16.1 numbering, whose number is also a section
of the release, ask on the tracking issue for the module name and the id
suffix (existing ids use a short word, as in `rubi_7_3_4_misc_r15`).

### Rules

A rule's names come from its locator in `data/rubi-rules.tsv`: the section
path and number of the row's locator marked 4.16.1 or list (the row's own
number when it carries that mark, else the first such locator after "also").
Every row has one except a row marked release only (see below). A release
number is not a rule-list number: the list may number a different rule `n` in
the same section. The locator can
also be in another section than the one you claimed; the declarations still
go in your section's module.

For the rule at rule-list locator `#n` of section `7.1.1`:

| Item | Convention | Example |
|---|---|---|
| Declaration | `rubi` + section digits + `r` + `n` | `rubi711r1` |
| `id` | `integration.rubi_` + section with `_` + `_r` + `n` | `integration.rubi_7_1_1_r1` |
| `legacyId` | `rubi:` + the TSV's section path + `:` + `n` | `rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.1 (a+b arcsinh(c x))^n:1` |
| `description` | `RUBI` + section + `#n` | `RUBI 7.1.1 #1` |
| `provenance` | `migrated legacyId rubiLocator` (`OSR/IntegrationNum1/Provenance.lean`); the locator is the section path + `.m#` + `n` | `migrated "rubi:7 …:1" "7 …/7.1.1 (a+b arcsinh(c x))^n.m#1"` |

The status inventory finds a rule by its `legacyId` and recognizes any of the
row's locators, so copy the section path from the TSV exactly. `migrated`
records Rubi 4.16.1; for a locator marked list (`rubi_version` 4.17.3.0 in
the TSV), ask on the tracking issue. To check whether a rule is already stated:
`grep -rn 'legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.1 (a+b arcsinh(c x))^n:1"' OSR`.

A row marked release only has no number in the list. Name it by its release
locator, the row's own section and number, as the existing release entries
do (`OSR/IntegrationRelease4173.lean`, `OSR/Handoff/Lp51Algebra.lean`). The
section path is the one in
[`data/rubi-release-rules.tsv`](data/rubi-release-rules.tsv). For rule `#n`
of release section `1.1.1.1`:

| Item | Convention | Example |
|---|---|---|
| Declaration | `r` + section digits + `c` + `n` | `r1111c10` |
| `id` | `integration.release4173_` + section with `_` + `_r` + `n` | `integration.release4173_1_1_1_1_r10` |
| `legacyId` | `rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:` + section path + `.m:` + `n` | `rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:10` |
| `description` | `Rubi 4.17.3.0` + section + `#n` | `Rubi 4.17.3.0 1.1.1.1 #10` |
| `provenance` | one `Rubi` source: the section path + `.m#` + `n`, revision `f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4` | `{method := .derived, sources := [{name := "Rubi", locator := "1 …/1.1.1.1 (a+b x)^m.m#10", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}` |

Theorem names and variants follow the table below with the declaration
name in place of `rubi711r1` (`r1111c10_real`, `r1111c10Nondeg`, id suffix
`_nondegenerate`). Before you start, grep for the `legacyId`: some
release-only rules are already stated.

Transcribe the rule as Rubi states it, following
[docs/integration.md](docs/integration.md#encoding): no simplification,
left-nested binary `.add` and `.mul`, `FreeQ` as `independent`, conditions as
`Cond` values. `priority` orders rules in the exported profile and is not
part of any proof; copy the value from a neighboring rule, and the
maintainer sets it at review.

### Theorems

| What | Name | Type |
|---|---|---|
| Proof over ℝ / ℂ | `rubi711r1_real`, `rubi711r1_complex` | `rubi711r1.Holds .real` |
| Proof under `fractional_powers/1` | `rubi711r1_holdsF_real`, `rubi711r1_holdsF_complex` | `rubi711r1.HoldsF .real` |
| Counterexample over ℝ / ℂ | `rubi711r2_counterexample_real`, `rubi711r2_counterexample_complex` | `¬ rubi711r2.Holds .real` |
| Strengthened variant | declaration `rubi711r2Nondeg`, id `…_r2_nondegenerate` | `rubi711r2Nondeg.Holds .real` |
| Corrected variant | id `…_corrected`, as in `OSR/IntegrationCorrected.lean` | |

### Recording a counterexample

Never change a transcribed rule to make it true. If it is false, keep it and:

1. prove `¬ rule.Holds d` with an explicit witness, using
   `not_antiderivHoldsUnder`, `not_antiderivRecHolds_result`,
   `not_antiderivRecHolds_integrand`, or their `Subst` forms
   (`OSR/Calculus.lean`);
2. list the theorem under `counterexamples` in the rule's `CEntry`;
3. add a finding that names the witness and the missing condition, in the
   form of the existing ones: `"counterexample: at a = 1, n = -3 and the other
   metavariables 0 the conditions hold and the integrand is defined
   everywhere, but the result is not defined at x = 1 (Lean theorem
   rubi711r2_counterexample_real). …"`.

### Adding a strengthened or corrected variant

A strengthened variant copies the refuted rule, keeps its `legacyId`, appends
the missing condition, and takes the id suffix `_nondegenerate`. Its entry has
a finding starting `"strengthened: the condition … is appended to the
converted v0.1 conditions. …"` that names the parent, which stays refuted. A
corrected variant changes the result instead (suffix `_corrected`, finding
starting `"corrected: corrects …"`). Because the variant shares the parent's
`legacyId`, the inventory counts the Rubi rule as proved once the variant is.

### Proving an existing unproved rule

Put the proof in your section module, then edit the rule's existing
`CEntry` in `OSR/Integration.lean`: move the domain from `unproved` to
`proofs` and update the `complex:` finding. Do not change any other entry.

### Rules with non-integer powers

OSR v1 reads `arith1#power(u, p)` only at integer exponents. The extension
`fractional_powers/1` gives the same rule data a second reading in which
`u ^ p` is `Real.rpow u p` over ℝ (for `u > 0`, or `u ≠ 0` with an integer
exponent) and the principal `Complex.cpow u p` over ℂ (for `u` off the
branch cut, or `u ≠ 0` with an integer exponent). Every other symbol keeps
its v1 meaning. The semantics is
[`OSR/FractionalPower/Semantics.lean`](OSR/FractionalPower/Semantics.lean),
and [docs/fork-changes.md](docs/fork-changes.md) explains it. A rule's
statement under the extension is `rule.HoldsF d`: the v1 statement with the
extension's evaluation and definedness.

Release rule 1.1.1.1 #4 is a complete example
([`OSR/FractionalPower/Binomial.lean`](OSR/FractionalPower/Binomial.lean)):
`r1111c4_holds` proves the rule once over any field with a `PowerCalc`
structure ([`OSR/FractionalPower/Toolkit.lean`](OSR/FractionalPower/Toolkit.lean)),
and `r1111c4_real` and `r1111c4_complex` instantiate it. The rules proved
before section modules existed keep these names in `OSR.FractionalPower`;
new proofs follow the steps below.

```lean
theorem r1111c4_real : OSR.Lp47Algebra.r1111c4.HoldsF .real := …
theorem r1111c4_complex : OSR.Lp47Algebra.r1111c4.HoldsF .complex := …
```

To prove a rule under the extension:

1. The rule must already be an entry of the v1 catalogue (the export checks
   this); leave its statement as it is. A rule whose conditions no integer
   exponent meets (for example `0 < p < 1`) has no v1 proof: its integrand is
   never defined under v1, so a v1 proof would be vacuous. It is proved under
   the extension only.
2. Prove it in your section's module (`OSR/Rubi/Section1_1_1_2.lean`,
   namespace `OSR.Rubi.Section1_1_1_2`), next to its v1 statement, with the
   theorem names `<declaration>_holdsF_real` and
   `<declaration>_holdsF_complex` (type `<declaration>.HoldsF .real` and
   `.complex`), so they do not clash with the v1 theorems. The module imports
   `OSR.FractionalPower.Toolkit` for `PowerCalc` and the extension's
   statement.
3. In your [records module](#records-modules), add one `Entry` to
   `fractionalRecords` naming the rule, where it is declared, and its
   theorems. A module with only extension proofs needs no other wiring: no
   `entries` and no `integrationEntries`.

`just export` audits each record (the rule equals its v1 entry, each theorem
has type `HoldsF` of that rule and uses only the standard axioms) and writes
`integration.fractional_powers.json`. The status inventory counts a rule as
fully proved once it is proved under the extension, or once its
v1 proof has only integer exponents (constants, or variables that its
conditions force to be integers); otherwise a v1 proof counts as proved for
integer exponents only. Over ℝ, instances with a negative base and a
non-integer exponent are excluded, not unproved: such a power is undefined in
the reals. Over ℂ, bases on the branch cut (the non-positive reals) are
excluded except for integer exponents.

### Generated files

Never edit generated files by hand: `STATUS.md`, everything in `site/`,
the two rule lists in `data/`, the counts in `README.md`, and anything under
`generated/`. The maintainer regenerates them after merging (`just export`,
then `just status`).

## The bar for merging

A pull request is merged when:

- it has no `sorry`, `admit`, or new `axiom`, and every theorem depends only
  on `propext`, `Classical.choice`, and `Quot.sound` (so no `native_decide`);
- every existing status stays the same, except that unproved becomes proved
  (or refuted, with a counterexample) and new variants are added;
- it adds files only, apart from the entries it changes in place (stated
  modules, `OSR/Integration.lean` for an existing unproved rule);
- `just verify-changed` passes: build and tests, and the export audit;
- the pull request description lists each rule with its status before and
  after, per domain.

## How verification works

There is no hosted CI yet. When a pull request is ready for review, a
maintainer merges it and runs `just verify-changed` locally (build and tests,
a scan for `sorry`, `axiom`, `native_decide` and similar in the added lines,
export with its type and axiom audit of every record, and schema validation;
`--replay` adds a kernel replay of the changed modules with `leanchecker`), then `just status`
to compare the statuses with the ones your pull request claims, and reports
the result on the pull request. A pull request written for the earlier layout
(records appended to `OSR/FractionalPower/Catalog.lean`, lines added to
`OSR.lean` and `justfile`) still merges: the maintainer converts it with
`scripts/convert_old_pr.py`, which moves its records into a records module. Before
asking for review, run the checks that [AGENTS.md](AGENTS.md#verify-before-the-pull-request) lists.

## Questions and problems

Ask on the chapter's tracking issue, or open a
[question](https://github.com/Sharom-Labs/OSR-Lean/issues/new?template=question.yml).
If you find a rule that is transcribed wrongly, a finding that is wrong, or a
statement that does not say what it should, open a
[rule problem](https://github.com/Sharom-Labs/OSR-Lean/issues/new?template=rule-problem.yml).

## License

OSR-Lean is MIT-licensed ([LICENSE.md](LICENSE.md)); by contributing you agree
that your contribution is licensed the same way.
