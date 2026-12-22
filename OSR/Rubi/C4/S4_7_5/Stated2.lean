module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.7.5 Inert trig functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_7_5

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.7.5 #17 -/
def rule17 : CRule where
  id := "integration.rubi_4_7_5_r17"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:17"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205571
  description := "RUBI 4.7.5 #17"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:17" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#17"

/-- The heads `rule17` uses, with their registered meanings. -/
noncomputable def rule17.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #18 -/
def rule18 : CRule where
  id := "integration.rubi_4_7_5_r18"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:18"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205572
  description := "RUBI 4.7.5 #18"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:18" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#18"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #21 -/
def rule21 : CRule where
  id := "integration.rubi_4_7_5_r21"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .coth (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205575
  description := "RUBI 4.7.5 #21"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:21" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#21"

/-- The heads `rule21` uses, with their registered meanings. -/
noncomputable def rule21.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #22 -/
def rule22 : CRule where
  id := "integration.rubi_4_7_5_r22"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:22"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .tanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205576
  description := "RUBI 4.7.5 #22"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:22" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#22"

/-- The heads `rule22` uses, with their registered meanings. -/
noncomputable def rule22.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #24 -/
def rule24 : CRule where
  id := "integration.rubi_4_7_5_r24"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:24"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .tan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.pow (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205578
  description := "RUBI 4.7.5 #24"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:24" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#24"

/-- The heads `rule24` uses, with their registered meanings. -/
noncomputable def rule24.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #26 -/
def rule26 : CRule where
  id := "integration.rubi_4_7_5_r26"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:26"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cot (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.pow (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")]))) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .cot (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205580
  description := "RUBI 4.7.5 #26"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:26" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#26"

/-- The heads `rule26` uses, with their registered meanings. -/
noncomputable def rule26.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #27 -/
def rule27 : CRule where
  id := "integration.rubi_4_7_5_r27"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:27"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .tanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .sech (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.int 2)))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .tanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205581
  description := "RUBI 4.7.5 #27"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:27" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#27"

/-- The heads `rule27` uses, with their registered meanings. -/
noncomputable def rule27.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #28 -/
def rule28 : CRule where
  id := "integration.rubi_4_7_5_r28"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:28"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .coth (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .csch (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.int 2)))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")]))) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .coth (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205582
  description := "RUBI 4.7.5 #28"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:28" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#28"

/-- The heads `rule28` uses, with their registered meanings. -/
noncomputable def rule28.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #31 -/
def rule31 : CRule where
  id := "integration.rubi_4_7_5_r31"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:31"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .tanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .coth (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.var "n")) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2))) (.pow (.var "x") (.int 2))))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .tanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.var "n"),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205585
  description := "RUBI 4.7.5 #31"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:31" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#31"

/-- The heads `rule31` uses, with their registered meanings. -/
noncomputable def rule31.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #32 -/
def rule32 : CRule where
  id := "integration.rubi_4_7_5_r32"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .coth (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .tanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.var "n")) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2))) (.pow (.var "x") (.int 2))))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .coth (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.var "n"),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205586
  description := "RUBI 4.7.5 #32"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:32" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#32"

/-- The heads `rule32` uses, with their registered meanings. -/
noncomputable def rule32.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #33 -/
def rule33 : CRule where
  id := "integration.release4173_4_7_5_r33"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:33"
  shape := .antiderivSubst; x := "x"
  body := (.fn "u" (.args [(.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  priority := 205587
  description := "Rubi 4.17.3.0 4.7.5 #33"
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#33"

/-- The heads `rule33` uses, with their registered meanings. -/
noncomputable def rule33.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #34 -/
def rule34 : CRule where
  id := "integration.release4173_4_7_5_r34"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:34"
  shape := .antiderivSubst; x := "x"
  body := (.fn "u" (.args [(.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  priority := 205588
  description := "Rubi 4.17.3.0 4.7.5 #34"
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#34"

/-- The heads `rule34` uses, with their registered meanings. -/
noncomputable def rule34.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #37 -/
def rule39 : CRule where
  id := "integration.rubi_4_7_5_r37"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:37"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205593
  description := "RUBI 4.7.5 #37"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:37" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#37"

/-- The heads `rule39` uses, with their registered meanings. -/
noncomputable def rule39.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #38 -/
def rule40 : CRule where
  id := "integration.rubi_4_7_5_r38"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:38"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205594
  description := "RUBI 4.7.5 #38"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:38" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#38"

/-- The heads `rule40` uses, with their registered meanings. -/
noncomputable def rule40.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #41 -/
def rule43 : CRule where
  id := "integration.rubi_4_7_5_r41"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:41"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .coth (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205597
  description := "RUBI 4.7.5 #41"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:41" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#41"

/-- The heads `rule43` uses, with their registered meanings. -/
noncomputable def rule43.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #42 -/
def rule44 : CRule where
  id := "integration.rubi_4_7_5_r42"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:42"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .tanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205598
  description := "RUBI 4.7.5 #42"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:42" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#42"

/-- The heads `rule44` uses, with their registered meanings. -/
noncomputable def rule44.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #47 -/
def rule49 : CRule where
  id := "integration.rubi_4_7_5_r47"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:47"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205603
  description := "RUBI 4.7.5 #47"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:47" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#47"

/-- The heads `rule49` uses, with their registered meanings. -/
noncomputable def rule49.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #48 -/
def rule50 : CRule where
  id := "integration.rubi_4_7_5_r48"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:48"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .sech (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205604
  description := "RUBI 4.7.5 #48"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:48" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#48"

/-- The heads `rule50` uses, with their registered meanings. -/
noncomputable def rule50.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #49 -/
def rule51 : CRule where
  id := "integration.rubi_4_7_5_r49"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:49"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205605
  description := "RUBI 4.7.5 #49"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:49" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#49"

/-- The heads `rule51` uses, with their registered meanings. -/
noncomputable def rule51.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #50 -/
def rule52 : CRule where
  id := "integration.rubi_4_7_5_r50"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:50"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .csch (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205606
  description := "RUBI 4.7.5 #50"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:50" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#50"

/-- The heads `rule52` uses, with their registered meanings. -/
noncomputable def rule52.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #53 -/
def rule55 : CRule where
  id := "integration.rubi_4_7_5_r53"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:53"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .coth (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.pow (.var "x") (.var "n")) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205609
  description := "RUBI 4.7.5 #53"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:53" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#53"

/-- The heads `rule55` uses, with their registered meanings. -/
noncomputable def rule55.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #54 -/
def rule56 : CRule where
  id := "integration.rubi_4_7_5_r54"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:54"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .tanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.pow (.var "x") (.var "n")) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205610
  description := "RUBI 4.7.5 #54"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:54" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#54"

/-- The heads `rule56` uses, with their registered meanings. -/
noncomputable def rule56.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #59 -/
def rule59 : CRule where
  id := "integration.release4173_4_7_5_r59"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:59"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 205613
  description := "Rubi 4.17.3.0 4.7.5 #59"
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#59"

/-- The heads `rule59` uses, with their registered meanings. -/
noncomputable def rule59.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #60 -/
def rule60 : CRule where
  id := "integration.release4173_4_7_5_r60"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:60"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  excluded := [(.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 205614
  description := "Rubi 4.17.3.0 4.7.5 #60"
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#60"

/-- The heads `rule60` uses, with their registered meanings. -/
noncomputable def rule60.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #70 -/
def rule70 : CRule where
  id := "integration.release4173_4_7_5_r70"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:70"
  shape := .antiderivSubst; x := "x"
  body := (.fn "u" (.args [(.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  priority := 205624
  description := "Rubi 4.17.3.0 4.7.5 #70"
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#70"

/-- The heads `rule70` uses, with their registered meanings. -/
noncomputable def rule70.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #66 -/
def rule71 : CRule where
  id := "integration.rubi_4_7_5_r66"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:66"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .mul (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.pow (.int 2) (.int (-1)))))) (.var "m"))) (.pow (.pow (.app1 .sin (.app2 .mul (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.int 2) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .sin (.app2 .mul (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.int 2) (.var "m")))) (.pow (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .mul (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.pow (.int 2) (.int (-1)))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "v0", "v1", "m"]
  conditions := [.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .ne (.var "v1") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 205625
  description := "RUBI 4.7.5 #66"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:66" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#66"

/-- The heads `rule71` uses, with their registered meanings. -/
noncomputable def rule71.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #33 -/
def listRule33 : CRule where
  id := "integration.rubi_4_7_5_r33"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:33"
  shape := .antiderivSubst; x := "x"
  body := (.fn "u" (.args [(.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  priority := 205639
  description := "RUBI 4.7.5 #33"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:33" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#33"

/-- The heads `listRule33` uses, with their registered meanings. -/
noncomputable def listRule33.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #34 -/
def listRule34 : CRule where
  id := "integration.rubi_4_7_5_r34"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:34"
  shape := .antiderivSubst; x := "x"
  body := (.fn "u" (.args [(.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  priority := 205640
  description := "RUBI 4.7.5 #34"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:34" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#34"

/-- The heads `listRule34` uses, with their registered meanings. -/
noncomputable def listRule34.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #57 -/
def listRule57 : CRule where
  id := "integration.rubi_4_7_5_r57"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:57"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 205641
  description := "RUBI 4.7.5 #57"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:57" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#57"

/-- The heads `listRule57` uses, with their registered meanings. -/
noncomputable def listRule57.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #58 -/
def listRule58 : CRule where
  id := "integration.rubi_4_7_5_r58"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:58"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  excluded := [(.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 205642
  description := "RUBI 4.7.5 #58"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:58" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#58"

/-- The heads `listRule58` uses, with their registered meanings. -/
noncomputable def listRule58.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #65 -/
def listRule65 : CRule where
  id := "integration.rubi_4_7_5_r65"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:65"
  shape := .antiderivSubst; x := "x"
  body := (.fn "u" (.args [(.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  priority := 205643
  description := "RUBI 4.7.5 #65"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:65" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#65"

/-- The heads `listRule65` uses, with their registered meanings. -/
noncomputable def listRule65.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S4_7_5
