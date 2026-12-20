module

public import OSR.Integration

meta import OSR.Integration

@[expose] public section

/-!
# Integration tests: the axioms of every proof and counterexample of the catalogue

These tests check the entries listed in `OSR/Integration.lean` (`OSR.Integration.catalog`);
the entries of the modules of `OSR/Records/` are checked by their own generated tests
(`OSRTest/RecordChecks.lean`) and by the exporter.
-/

namespace OSRTest.Integration.Axioms

open OSR OSR.Calculus OSR.Integration

-- Proofs and counterexamples use the standard axioms only.
run_meta do
  for e in Integration.catalog do
    for (_, thm) in e.proofs ++ e.counterexamples do
      let forbidden := (← Lean.collectAxioms thm).toList.filter fun ax =>
        ax ∉ [``propext, ``Classical.choice, ``Quot.sound]
      unless forbidden.isEmpty do
        throwError "{thm} depends on {forbidden}"
end OSRTest.Integration.Axioms
