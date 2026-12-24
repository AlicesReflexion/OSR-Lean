module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.1.1 (a+b x)^m: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_1_1_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.1.1 #33 -/
def rule33 : CRule where
  id := "integration.release4173_1_1_1_1_r33"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "a") (.fn "Fx" (.args [(.var "x")])))
  result := (.app2 .mul (.var "a") (.var "I1"))
  integrals := [("I1", (.fn "Fx" (.args [(.var "x")])))]
  independent := ["a"]
  conditions := [.ne (.var "a") (.int 0)]
  priority := 200026
  description := "Rubi 4.17.3.0 1.1.1.1 #33"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#33"

/-- The heads `rule33` uses, with their registered meanings. -/
noncomputable def rule33.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S1_1_1_1
