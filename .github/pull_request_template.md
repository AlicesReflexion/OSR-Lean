<!-- Title: "<unit>: what changed", for example "C7.S7_1_1.Proofs: rules 1–3 over ℝ". -->

## Unit

Unit: <!-- C7.S7_1_1.Proofs -->
Claim issue: #

## Rules

<!-- One row per rule or variant this pull request changes, with its status before and after, per domain.
Statuses: unproved, proved for integer exponents only, fully proved, refuted, — (new variant). -->

| Rule | Theorems | ℝ before → after | ℂ before → after |
|---|---|---|---|
| 7.1.1 #1 `rule1` | `rule1_fractional_real` | integer exponents only → fully proved | unproved → unproved |
| 7.1.1 #2 `rule2` | `rule2_counterexample_real` | unproved → refuted | unproved → unproved |
| 7.1.1 #2 `rule2_nondegenerate` (new variant) | `rule2_nondegenerate_real` | — → fully proved | — → unproved |

Rules I tried and left open, and why:

## Checks

<!-- Paste each command's last lines, or write "not run". -->

- [ ] `just scope <your handle>`: only my unit's file changed, plus new `Lemmas/<Name>.lean` or `OSR/Toolkit/<Name>.lean` files.
- [ ] `just verify-changed`: build, scan, and the export audit passed, and it finds every new theorem.
- [ ] `#print axioms` of each new theorem shows only `propext`, `Classical.choice`, and `Quot.sound`.
- [ ] No rule's statement changed; no `sorry`, `admit`, `native_decide`, or new axiom; no generated file edited.
- [ ] Each counterexample has a docstring naming its witness, and each new variant has a finding and satisfiable conditions.
- [ ] I have read the statements this pull request proves (whether or not an agent wrote the proofs).

## Notes

<!-- Helpers worth reusing (and where they are), open cases, questions. -->
