module

public import OSR.HeadSemantics
public import OSR.Heads.ProductLog
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.9 Product logarithm function: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S8_9

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.9 #44 -/
def rule44 : CRule where
  id := "integration.rubi_8_9_r44"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:44"
  shape := .antiderivSubst; x := "x"
  body := (.fn "u" (.args [(.head ⟨"rubi1", "ProductLog"⟩ (.args [(.var "x")]))]))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "x") (.int 1)) (.app1 .exp (.var "x"))) (.fn "u" (.args [(.var "x")]))))]
  substs := [("I1", (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.var "x")])))]
  priority := 208085
  description := "RUBI 8.9 #44"
  provenance := migrated "rubi:8 Special functions/8.9 Product logarithm function:44" "8 Special functions/8.9 Product logarithm function.m#44"

/-- The heads `rule44` uses, with their registered meanings. -/
noncomputable def rule44.heads : List OSR.HeadSem := [OSR.Heads.productLog]

end

end OSR.Rubi.S8_9
