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

/-- Rubi 4.17.3.0 4.7.5 #1 -/
def rule1 : CRule where
  id := "integration.release4173_4_7_5_r1"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app1 .arctan (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app1 .arctan (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205555
  description := "Rubi 4.17.3.0 4.7.5 #1"
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#1"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #2 -/
def rule2 : CRule where
  id := "integration.release4173_4_7_5_r2"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:2"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app1 .arctan (.pow (.var "x") (.int (-1))))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app1 .arctan (.pow (.var "x") (.int (-1)))))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205556
  description := "Rubi 4.17.3.0 4.7.5 #2"
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#2"

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #3 -/
def rule3 : CRule where
  id := "integration.release4173_4_7_5_r3"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:3"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app1 .arctan (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app1 .arctan (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205557
  description := "Rubi 4.17.3.0 4.7.5 #3"
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#3"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #4 -/
def rule4 : CRule where
  id := "integration.release4173_4_7_5_r4"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:4"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app1 .arctan (.var "x"))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app1 .arctan (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205558
  description := "Rubi 4.17.3.0 4.7.5 #4"
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#4"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #5 -/
def rule5 : CRule where
  id := "integration.release4173_4_7_5_r5"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:5"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app1 .arccos (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app1 .arccos (.var "x")))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205559
  description := "Rubi 4.17.3.0 4.7.5 #5"
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#5"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #6 -/
def rule6 : CRule where
  id := "integration.release4173_4_7_5_r6"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:6"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app1 .arcsin (.var "x"))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app1 .arcsin (.var "x")))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205560
  description := "Rubi 4.17.3.0 4.7.5 #6"
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#6"

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #7 -/
def rule7 : CRule where
  id := "integration.release4173_4_7_5_r7"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:7"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.app2 .mul (.int 2) (.var "m")) (.app1 .arctan (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app1 .arctan (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205561
  description := "Rubi 4.17.3.0 4.7.5 #7"
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#7"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #8 -/
def rule8 : CRule where
  id := "integration.release4173_4_7_5_r8"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:8"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .mul (.app2 .mul (.int 2) (.var "m")) (.app1 .arctan (.pow (.var "x") (.int (-1))))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app1 .arctan (.pow (.var "x") (.int (-1)))))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .cot (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205562
  description := "Rubi 4.17.3.0 4.7.5 #8"
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#8"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #9 -/
def rule9 : CRule where
  id := "integration.release4173_4_7_5_r9"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:9"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app1 .arctan (.var "x"))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app1 .arctan (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205563
  description := "Rubi 4.17.3.0 4.7.5 #9"
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#9"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #10 -/
def rule10 : CRule where
  id := "integration.release4173_4_7_5_r10"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:10"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app1 .arcsin (.var "x"))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app1 .arcsin (.var "x")))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205564
  description := "Rubi 4.17.3.0 4.7.5 #10"
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#10"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #11 -/
def rule11 : CRule where
  id := "integration.release4173_4_7_5_r11"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:11"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.var "m") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.var "n") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.app2 .mul (.int 2) (.var "m")) (.app1 .arctan (.var "x"))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app1 .arctan (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "m", "c", "d", "b", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .int (.var "m"),
    .int (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205565
  description := "Rubi 4.17.3.0 4.7.5 #11"
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#11"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #3 -/
def rule61 : CRule where
  id := "integration.rubi_4_7_5_r3"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.app2 .mul (.var "c") (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.var "c")) (.var "p")) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  independent := ["a", "b", "d", "e", "c", "p"]
  conditions := [.eq (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.var "c"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205615
  description := "RUBI 4.7.5 #3"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:3" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#3"

/-- The heads `rule61` uses, with their registered meanings. -/
noncomputable def rule61.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #4 -/
def rule62 : CRule where
  id := "integration.rubi_4_7_5_r4"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.app2 .mul (.var "c") (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.var "c")) (.var "p")) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  independent := ["a", "b", "d", "e", "c", "p"]
  conditions := [.eq (.app2 .add (.var "b") (.var "c")) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205616
  description := "RUBI 4.7.5 #4"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:4" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#4"

/-- The heads `rule62` uses, with their registered meanings. -/
noncomputable def rule62.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #5 -/
def rule63 : CRule where
  id := "integration.rubi_4_7_5_r5"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.app2 .mul (.var "c") (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.var "c")) (.var "p")) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  independent := ["a", "b", "d", "e", "c", "p"]
  conditions := [.eq (.app2 .add (.var "b") (.var "c")) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205617
  description := "RUBI 4.7.5 #5"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:5" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#5"

/-- The heads `rule63` uses, with their registered meanings. -/
noncomputable def rule63.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #6 -/
def rule72 : CRule where
  id := "integration.rubi_4_7_5_r6"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))) (.var "p"))))]
  independent := ["a", "c", "d", "n", "b", "p"]
  conditions := [.int (.var "n"),
    .int (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205626
  description := "RUBI 4.7.5 #6"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:6" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#6"

/-- The heads `rule72` uses, with their registered meanings. -/
noncomputable def rule72.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #7 -/
def rule73 : CRule where
  id := "integration.rubi_4_7_5_r7"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.app2 .mul (.var "b") (.pow (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))) (.var "p"))))]
  independent := ["a", "c", "d", "n", "b", "p"]
  conditions := [.int (.var "n"),
    .int (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205627
  description := "RUBI 4.7.5 #7"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:7" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#7"

/-- The heads `rule73` uses, with their registered meanings. -/
noncomputable def rule73.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #11 -/
def rule77 : CRule where
  id := "integration.rubi_4_7_5_r11"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))))]
  independent := ["a", "c", "d", "b", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205631
  description := "RUBI 4.7.5 #11"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:11" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#11"

/-- The heads `rule77` uses, with their registered meanings. -/
noncomputable def rule77.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #67 -/
def rule79 : CRule where
  id := "integration.rubi_4_7_5_r67"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))))]
  independent := ["a", "p"]
  conditions := [.nint (.var "p"),
    .int (.fn "k" (.args [(.var "p")])),
    .ne (.var "a") (.int 0)]
  priority := 205633
  description := "RUBI 4.7.5 #67"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:67" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#67"

/-- The heads `rule79` uses, with their registered meanings. -/
noncomputable def rule79.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #68 -/
def rule80 : CRule where
  id := "integration.rubi_4_7_5_r68"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:68"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.fn "v" (.args [(.var "x")])) (.var "m")) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.pow (.fn "v" (.args [(.var "x")])) (.var "m")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.var "p")))))]
  independent := ["m", "p"]
  conditions := [.nint (.var "p"),
    .int (.fn "k" (.args [(.var "p")])),
    .ne (.var "m") (.int 0)]
  priority := 205634
  description := "RUBI 4.7.5 #68"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:68" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#68"

/-- The heads `rule80` uses, with their registered meanings. -/
noncomputable def rule80.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #69 -/
def rule81 : CRule where
  id := "integration.rubi_4_7_5_r69"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:69"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.var "m")) (.pow (.fn "w" (.args [(.var "x")])) (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.var "m")) (.pow (.fn "w" (.args [(.var "x")])) (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.fn "w" (.args [(.var "x")])) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.var "p")))) (.pow (.fn "w" (.args [(.var "x")])) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["m", "n", "p"]
  conditions := [.nint (.var "p"),
    .int (.fn "k" (.args [(.var "p")])),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205635
  description := "RUBI 4.7.5 #69"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:69" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#69"

/-- The heads `rule81` uses, with their registered meanings. -/
noncomputable def rule81.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #70 -/
def rule82 : CRule where
  id := "integration.rubi_4_7_5_r70"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:70"
  shape := .antiderivRec; x := "x"
  body := (.fn "u" (.args [(.var "x")]))
  result := (.var "I1")
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  priority := 205636
  description := "RUBI 4.7.5 #70"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:70" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#70"

/-- The heads `rule82` uses, with their registered meanings. -/
noncomputable def rule82.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #71 -/
def rule85 : CRule where
  id := "integration.rubi_4_7_5_r71"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:71"
  shape := .antiderivRec; x := "x"
  body := (.fn "u" (.args [(.var "x")]))
  result := (.var "I1")
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  priority := 205638
  description := "RUBI 4.7.5 #71"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:71" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#71"

/-- The heads `rule85` uses, with their registered meanings. -/
noncomputable def rule85.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S4_7_5
