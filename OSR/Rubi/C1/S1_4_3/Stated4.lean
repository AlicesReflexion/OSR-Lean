module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.4.3 Miscellaneous algebraic functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_4_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.4.3 #104 -/
def rule60 : CRule where
  id := "integration.rubi_1_4_3_r104"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:104"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "nn")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.int (-1)) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "nn")))) (.var "p"))) (.pow (.pow (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .mul (.int (-1)) (.var "q"))) (.int (-1)))))]
  independent := ["c", "d", "n", "q", "a", "b", "nn", "p"]
  conditions := [.nint (.var "p"),
    .int (.var "q"),
    .gt (.int 0) (.var "q"),
    .int (.fn "j" (.args [(.var "nn"), (.var "n")])),
    .gt (.fn "j" (.args [(.var "nn"), (.var "n")])) (.int 0),
    .eq (.var "nn") (.app2 .mul (.pow (.int 2) (.fn "j" (.args [(.var "nn"), (.var "n")]))) (.var "n")),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "nn") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.var "n"))))]
  priority := 203287
  description := "RUBI 1.4.3 #104"
  provenance := migratedList "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:104" "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#104"

/-- The heads `rule60` uses, with their registered meanings. -/
noncomputable def rule60.heads : List OSR.HeadSem := []

/-- RUBI 1.4.3 #105 -/
def rule61 : CRule where
  id := "integration.rubi_1_4_3_r105"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:105"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "nn")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.int (-1)) (.var "q")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "nn")))) (.var "p"))) (.pow (.pow (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .mul (.int (-1)) (.var "q"))) (.int (-1)))))]
  independent := ["e", "m", "c", "d", "n", "q", "a", "b", "nn", "p"]
  conditions := [.nint (.var "p"),
    .int (.var "q"),
    .gt (.int 0) (.var "q"),
    .int (.fn "j" (.args [(.var "nn"), (.var "n")])),
    .gt (.fn "j" (.args [(.var "nn"), (.var "n")])) (.int 0),
    .eq (.var "nn") (.app2 .mul (.pow (.int 2) (.fn "j" (.args [(.var "nn"), (.var "n")]))) (.var "n")),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "nn") (.int 0)]
  priority := 203288
  description := "RUBI 1.4.3 #105"
  provenance := migratedList "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:105" "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#105"

/-- The heads `rule61` uses, with their registered meanings. -/
noncomputable def rule61.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S1_4_3
