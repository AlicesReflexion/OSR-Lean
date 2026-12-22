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

/-- RUBI 1.3.4 #35 -/
def rule11 : CRule where
  id := "integration.rubi_1_3_4_r35"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:35"
  shape := .antiderivRec; x := "x"
  body := (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.fn "u" (.args [(.var "x")])) (.var "p")))]
  independent := ["p"]
  conditions := [.ne (.var "p") (.int 0)]
  priority := 203212
  description := "RUBI 1.3.4 #35"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:35" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#35"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := []

/-- RUBI 1.3.4 #36 -/
def rule12 : CRule where
  id := "integration.rubi_1_3_4_r36"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.fn "u" (.args [(.var "x")])) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))))]
  independent := ["c", "m", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203213
  description := "RUBI 1.3.4 #36"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:36" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#36"

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S1_4_2
