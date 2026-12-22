module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 2.3 Miscellaneous exponentials: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S2_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 2.3 #32 -/
def rule32 : CRule where
  id := "integration.release4173_2_3_r32"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn"))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))))))]
  independent := ["e", "f", "m", "F", "v0", "v1", "vn"]
  conditions := [.ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203342
  description := "Rubi 4.17.3.0 2.3 #32"
  provenance := release "2 Exponentials/2.3 Miscellaneous exponentials.m#32"

/-- The heads `rule32` uses, with their registered meanings. -/
noncomputable def rule32.heads : List OSR.HeadSem := []

/-- RUBI 2.3 #104 -/
def rule105 : CRule where
  id := "integration.rubi_2_3_r104"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:104"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.fn "v" (.args [(.var "x")])))) (.pow (.var "G") (.fn "w" (.args [(.var "x")]))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .add (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app1 .ln (.var "F"))) (.app2 .mul (.fn "w" (.args [(.var "x")])) (.app1 .ln (.var "G")))))))]
  independent := ["F", "G"]
  conditions := [.ne (.var "F") (.int 1),
    .ne (.var "G") (.int 1)]
  priority := 203412
  description := "RUBI 2.3 #104"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:104" "2 Exponentials/2.3 Miscellaneous exponentials.m#104"

/-- The heads `rule105` uses, with their registered meanings. -/
noncomputable def rule105.heads : List OSR.HeadSem := []

/-- RUBI 2.3 #28 -/
def listRule28 : CRule where
  id := "integration.rubi_2_3_r28"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn"))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))))))]
  independent := ["u0", "u1", "m", "F", "v0", "v1", "vn"]
  conditions := [.ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203426
  description := "RUBI 2.3 #28"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:28" "2 Exponentials/2.3 Miscellaneous exponentials.m#28"

/-- The heads `listRule28` uses, with their registered meanings. -/
noncomputable def listRule28.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S2_3
