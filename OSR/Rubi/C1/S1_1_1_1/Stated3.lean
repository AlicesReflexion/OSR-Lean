module

public import OSR.HeadSemantics
public import OSR.Heads.ImaginaryUnit
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.1.1 (a+b x)^m: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_1_1_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 9.1 #10 -/
def rule31 : CRule where
  id := "integration.rubi_9_1_r10"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")])))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  priority := 200024
  description := "RUBI 9.1 #10"
  provenance := migrated "rubi:9 Miscellaneous/9.1 Integrand simplification rules:10" "9 Miscellaneous/9.1 Integrand simplification rules.m#10"

/-- The heads `rule31` uses, with their registered meanings. -/
noncomputable def rule31.heads : List OSR.HeadSem := []

/-- RUBI 9.1 #11 -/
def rule32 : CRule where
  id := "integration.rubi_9_1_r11"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.int 0) (.app2 .mul (.var "a") (.head ⟨"nums1", "i"⟩ (.args [])))) (.fn "u" (.args [(.var "x")])))
  result := (.app2 .mul (.app2 .add (.int 0) (.app2 .mul (.var "a") (.head ⟨"nums1", "i"⟩ (.args [])))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  independent := ["a"]
  conditions := [.eq (.pow (.var "a") (.int 2)) (.int 1)]
  priority := 200025
  description := "RUBI 9.1 #11"
  provenance := migrated "rubi:9 Miscellaneous/9.1 Integrand simplification rules:11" "9 Miscellaneous/9.1 Integrand simplification rules.m#11"

/-- The heads `rule32` uses, with their registered meanings. -/
noncomputable def rule32.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

end

end OSR.Rubi.S1_1_1_1
