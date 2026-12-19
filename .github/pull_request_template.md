## Section

<!-- The section you claimed, for example: 7.1.1 (a+b arcsinh(c x))^n. Link the tracking issue. -->

Section:
Tracking issue: #

## Rules

<!-- One line per rule this pull request covers, with its status before and after, per domain.
Statuses: unproved, proved for integer exponents only, fully proved, refuted; add a line for each new variant. -->

| Rule | ℝ before → after | ℂ before → after | Theorems |
|---|---|---|---|
| 7.1.1 #1 `integration.rubi_7_1_1_r1` | unproved → fully proved | unproved → unproved | `rubi711r1_real` |
| 7.1.1 #2 `integration.rubi_7_1_1_r2_nondegenerate` (new variant) | — → fully proved | — → unproved | `rubi711r2Nondeg_real` |

## Checklist

- [ ] No `sorry`, `admit`, new `axiom`, or `native_decide`; every theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.
- [ ] Every existing status is unchanged, except unproved → proved or refuted, and added variants.
- [ ] Rules are transcribed as Rubi states them; refuted rules are kept, with a counterexample and a finding.
- [ ] Ids, `legacyId`s, and theorem names follow CONTRIBUTING.md; `legacyId` matches `data/rubi-rules.tsv` (or, for a release-only rule, `data/rubi-release-rules.tsv`).
- [ ] The module is wired in (`OSR/Integration.lean` catalogue and `justfile` `check`).
- [ ] My module and `OSR.Integration` build locally.
- [ ] No generated file is edited (`STATUS.md`, `site/`, `data/rubi-rules.tsv`, README counts).
- [ ] If AI assistance was used, I have read and checked the statements and proofs myself.

## Notes

<!-- Anything the reviewer should know: open cases, helper lemmas worth reusing, questions. -->
