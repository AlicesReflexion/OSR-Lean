module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.4.2 Algebraic function normalization: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_4_2

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.4.2 #17 -/
def rule17 : CRule where
  id := "integration.rubi_1_4_2_r17"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.2 Algebraic function normalization:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.var "q"))))]
  independent := ["z0", "z1", "m", "u0", "u1", "u2", "p", "v0", "v1", "v2", "q"]
  conditions := [.ne (.var "z1") (.int 0),
    .ne (.var "u2") (.int 0),
    .or (.ne (.var "u0") (.int 0)) (.ne (.var "u1") (.int 0)),
    .ne (.var "v2") (.int 0),
    .or (.ne (.var "v0") (.int 0)) (.ne (.var "v1") (.int 0))]
  priority := 203218
  description := "RUBI 1.4.2 #17"
  provenance := migratedList "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.2 Algebraic function normalization:17" "1 Algebraic functions/1.4 Miscellaneous/1.4.2 Algebraic function normalization.m#17"

/-- The heads `rule17` uses, with their registered meanings. -/
noncomputable def rule17.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S1_4_2
