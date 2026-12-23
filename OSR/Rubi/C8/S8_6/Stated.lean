module

public import OSR.HeadSemantics
public import OSR.Heads.IncompleteGamma
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.6 Gamma functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S8_6

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.6 #1 -/
def rule1 : CRule where
  id := "integration.rubi_8_6_r1"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:1"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))))
  independent := ["n", "a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207987
  description := "RUBI 8.6 #1"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:1" "8 Special functions/8.6 Gamma functions.m#1"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #3 -/
def rule4 : CRule where
  id := "integration.rubi_8_6_r3"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "b") (.var "x"))]))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1)))))]
  independent := ["n", "b"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.var "b") (.int 0)]
  priority := 207989
  description := "RUBI 8.6 #3"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:3" "8 Special functions/8.6 Gamma functions.m#3"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #4 -/
def rule5 : CRule where
  id := "integration.rubi_8_6_r4"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1)))))]
  independent := ["n", "b"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "b") (.int 0)]
  priority := 207990
  description := "RUBI 8.6 #4"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:4" "8 Special functions/8.6 Gamma functions.m#4"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #6 -/
def rule7 : CRule where
  id := "integration.rubi_8_6_r6"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)), (.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m"))) (.int (-1)))))
  independent := ["d", "m", "n", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207992
  description := "RUBI 8.6 #6"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:6" "8 Special functions/8.6 Gamma functions.m#6"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #6 for `n` that is not `1`, `2`, …. -/
def rule7_nondegenerate : CRule where
  id := "integration.rubi_8_6_r6_nondegenerate"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)), (.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m"))) (.int (-1)))))
  independent := ["d", "m", "n", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .or (.nint (.var "n")) (.ge (.int 0) (.var "n"))]
  priority := 207992
  description := "RUBI 8.6 #6"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:6" "8 Special functions/8.6 Gamma functions.m#6"

/-- The heads `rule7_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule7_nondegenerate.heads : List OSR.HeadSem := rule7.heads

/-- RUBI 8.6 #7 -/
def rule8 : CRule where
  id := "integration.rubi_8_6_r7"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:7"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "b") (.int (-1)))) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.var "x")]))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207993
  description := "RUBI 8.6 #7"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:7" "8 Special functions/8.6 Gamma functions.m#7"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #8 -/
def rule9 : CRule where
  id := "integration.rubi_8_6_r8"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.var "I1") (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.int (-1))))),
    ("I2", (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["n", "a", "b", "c", "d"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  priority := 207994
  description := "RUBI 8.6 #8"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:8" "8 Special functions/8.6 Gamma functions.m#8"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #9 -/
def rule11 : CRule where
  id := "integration.rubi_8_6_r9"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207996
  description := "RUBI 8.6 #9"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:9" "8 Special functions/8.6 Gamma functions.m#9"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #18 -/
def rule21 : CRule where
  id := "integration.rubi_8_6_r18"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:18"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d"))) (.int (-1)))))]
  independent := ["p", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 208006
  description := "RUBI 8.6 #18"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:18" "8 Special functions/8.6 Gamma functions.m#18"

/-- The heads `rule21` uses, with their registered meanings. -/
noncomputable def rule21.heads : List OSR.HeadSem := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #19 -/
def rule22 : CRule where
  id := "integration.rubi_8_6_r19"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:19"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  independent := ["p", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208007
  description := "RUBI 8.6 #19"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:19" "8 Special functions/8.6 Gamma functions.m#19"

/-- The heads `rule22` uses, with their registered meanings. -/
noncomputable def rule22.heads : List OSR.HeadSem := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #20 -/
def rule23 : CRule where
  id := "integration.rubi_8_6_r20"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["e", "m", "p", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  excluded := [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))),
    (.app2 .mul (.var "e") (.var "x"))]
  priority := 208008
  description := "RUBI 8.6 #20"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:20" "8 Special functions/8.6 Gamma functions.m#20"

/-- The heads `rule23` uses, with their registered meanings. -/
noncomputable def rule23.heads : List OSR.HeadSem := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #20 for `m` that is not an integer and `p` that is not `1`, `2`, …. -/
def rule23_nondegenerate : CRule where
  id := "integration.rubi_8_6_r20_nondegenerate"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["e", "m", "p", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .nint (.var "m")]
  excluded := [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]
  priority := 208008
  description := "RUBI 8.6 #20"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:20" "8 Special functions/8.6 Gamma functions.m#20"

/-- The heads `rule23_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule23_nondegenerate.heads : List OSR.HeadSem := rule23.heads

/-- RUBI 8.6 #20 for an integer `b d n`: only the branch cut of `ln(c x^n)` is left out. -/
def rule23_integer_shift : CRule where
  id := "integration.rubi_8_6_r20_integer_shift"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["e", "m", "p", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .int (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n"))]
  excluded := [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 208008
  description := "RUBI 8.6 #20"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:20" "8 Special functions/8.6 Gamma functions.m#20"

/-- The heads `rule23_integer_shift` uses, with their registered meanings. -/
noncomputable def rule23_integer_shift.heads : List OSR.HeadSem := rule23.heads

/-- RUBI 8.6 #21 -/
def rule24 : CRule where
  id := "integration.rubi_8_6_r21"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:21"
  shape := .antiderivSubst; x := "x"
  body := (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))]))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["p", "f", "a", "b", "c", "d", "e", "n"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208009
  description := "RUBI 8.6 #21"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:21" "8 Special functions/8.6 Gamma functions.m#21"

/-- The heads `rule24` uses, with their registered meanings. -/
noncomputable def rule24.heads : List OSR.HeadSem := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #22 -/
def rule25 : CRule where
  id := "integration.rubi_8_6_r22"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:22"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))])))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["g", "h", "m", "p", "f", "a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "h"))) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208010
  description := "RUBI 8.6 #22"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:22" "8 Special functions/8.6 Gamma functions.m#22"

/-- The heads `rule25` uses, with their registered meanings. -/
noncomputable def rule25.heads : List OSR.HeadSem := [OSR.Heads.incompleteGamma]

end

end OSR.Rubi.S8_6
