module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.3: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_4_3

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.3.3 #16 -/
def rule23_miscellaneous : CRule where
  id := "integration.rubi_1_3_3_misc_r16"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.app2 .add (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n"))))]
  independent := ["g", "h", "i", "m", "d", "e", "f", "a", "b", "c", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "i"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "i"))) (.int 0),
    .int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .defined (.app1 .ln (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1))))),
    .ne (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]
  priority := 203251
  description := "RUBI 1.3.3 #16"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:16" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#16"

noncomputable def rule23_miscellaneous.heads : List OSR.HeadSem := []

/-- RUBI 1.3.3 #17 -/
def rule24_miscellaneous : CRule where
  id := "integration.rubi_1_3_3_misc_r17"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n"))))]
  independent := ["g", "i", "m", "d", "e", "f", "a", "c", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "i"))) (.int 0),
    .int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .defined (.app1 .ln (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1))))),
    .ne (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.int 0)]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]
  priority := 203252
  description := "RUBI 1.3.3 #17"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:17" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#17"

noncomputable def rule24_miscellaneous.heads : List OSR.HeadSem := []

/-- RUBI 1.3.3 #18 -/
def rule25_miscellaneous : CRule where
  id := "integration.rubi_1_3_3_misc_r18"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n"))))]
  independent := ["g", "h", "i", "m", "d", "e", "f", "a", "b", "c", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "i"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "i"))) (.int 0),
    .int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .defined (.app1 .ln (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1))))),
    .ne (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]
  priority := 203253
  description := "RUBI 1.3.3 #18"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:18" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#18"

noncomputable def rule25_miscellaneous.heads : List OSR.HeadSem := []

/-- RUBI 1.3.3 #19 -/
def rule26_miscellaneous : CRule where
  id := "integration.rubi_1_3_3_misc_r19"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n"))))]
  independent := ["g", "i", "m", "d", "e", "f", "a", "c", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "i"))) (.int 0),
    .int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .defined (.app1 .ln (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1))))),
    .ne (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.int 0)]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]
  priority := 203254
  description := "RUBI 1.3.3 #19"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:19" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#19"

noncomputable def rule26_miscellaneous.heads : List OSR.HeadSem := []

/-- RUBI 1.4.3 #105 -/
def rule61 : CRule where
  id := "integration.rubi_1_4_3_r105"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:105"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "nn")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.int (-1)) (.var "q")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "nn")))) (.var "p"))) (.pow (.pow (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .mul (.int (-1)) (.var "q"))) (.int (-1)))))]
  independent := ["e", "m", "c", "d", "n", "q", "a", "b", "nn", "p"]
  conditions := [.or (.int (.var "q")) (.gt (.var "c") (.int 0)),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.var "n"))))]
  priority := 203288
  description := "RUBI 1.4.3 #105"
  provenance := migratedList "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:105" "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#105"

/-- The heads `rule61` uses, with their registered meanings. -/
noncomputable def rule61.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S1_4_3
