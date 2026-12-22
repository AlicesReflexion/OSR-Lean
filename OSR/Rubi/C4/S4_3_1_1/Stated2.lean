module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.3.1.1 (a+b tan)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_3_1_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.3.1.1 #3 -/
def rule3 : CRule where
  id := "integration.rubi_4_3_1_1_r3"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:3"
  shape := .antideriv; x := "x"
  body := (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "c"), (.var "d")])) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.var "d") (.int (-1))))
  independent := ["c", "d"]
  conditions := [.ne (.fn "k" (.args [(.var "c"), (.var "d")])) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 204683
  description := "RUBI 4.3.1.1 #3"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:3" "4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n.m#3"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S4_3_1_1
