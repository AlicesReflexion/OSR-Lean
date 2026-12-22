module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.5 Hyperbolic integral functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S8_5

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.5 #27 -/
def rule29 : CRule where
  id := "integration.rubi_8_5_r27"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:27"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "F" (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "F" (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])))]
  substs := [("I1", (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))]
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207984
  description := "RUBI 8.5 #27"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:27" "8 Special functions/8.5 Hyperbolic integral functions.m#27"

/-- The heads `rule29` uses, with their registered meanings. -/
noncomputable def rule29.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S8_5
