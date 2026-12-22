module

public import OSR.HeadSemantics
public import OSR.Heads.Derivative
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.7.5 Inert trig functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_7_5

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 4.7.5 #12 -/
def rule12 : CRule where
  id := "integration.release4173_4_7_5_r12"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:12"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.var "f") (.pow (.var "d") (.int (-1))))])) (.app2 .add (.app2 .mul (.var "c") (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.var "f") (.pow (.var "d") (.int (-1))))])) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.var "f") (.pow (.var "d") (.int (-1))))])) (.int (-1)))))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.var "f") (.pow (.var "d") (.int (-1))))])) (.var "f")) (.app2 .add (.app2 .mul (.var "c") (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.var "f") (.pow (.var "d") (.int (-1))))])) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.var "f") (.pow (.var "d") (.int (-1))))])) (.int (-1)))))) (.pow (.var "d") (.int (-1))))))) (.var "p")))]
  independent := ["a", "c", "d", "b", "e", "f", "p"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "c") (.var "f")))) (.int 0),
    .rat (.app2 .mul (.var "f") (.pow (.var "d") (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205566
  description := "Rubi 4.17.3.0 4.7.5 #12"
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#12"

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 4.7.5 #13 -/
def rule13 : CRule where
  id := "integration.rubi_4_7_5_r13"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:13"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "a") (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "n")]))) (.pow (.app2 .mul (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.pow (.app2 .mul (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.pow (.fn "ff" (.args [(.var "c"), (.var "d")])) (.int (-1)))) (.int (-1)))) (.app2 .mul (.var "p") (.fn "k" (.args [(.var "n")]))))) (.pow (.app2 .mul (.var "a") (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.pow (.app2 .mul (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.pow (.fn "ff" (.args [(.var "c"), (.var "d")])) (.int (-1)))) (.app2 .mul (.var "p") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .mul (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.pow (.fn "ff" (.args [(.var "c"), (.var "d")])) (.int (-1)))) (.app2 .mul (.var "n") (.var "p"))))]
  independent := ["a", "c", "d", "p", "n"]
  conditions := [.nint (.var "n"),
    .int (.var "p"),
    .ne (.fn "ff" (.args [(.var "c"), (.var "d")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .int (.fn "k" (.args [(.var "n")]))]
  priority := 205567
  description := "RUBI 4.7.5 #13"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:13" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#13"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #14 -/
def rule14 : CRule where
  id := "integration.rubi_4_7_5_r14"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:14"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.var "p"))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "n")]))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.var "p"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.app2 .mul (.var "p") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.app2 .mul (.var "n") (.var "p"))))]
  independent := ["a", "b", "c", "d", "p", "n"]
  conditions := [.nint (.var "n"),
    .nint (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .int (.fn "k" (.args [(.var "n")]))]
  priority := 205568
  description := "RUBI 4.7.5 #14"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:14" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#14"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #15 -/
def rule15 : CRule where
  id := "integration.rubi_4_7_5_r15"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:15"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205569
  description := "RUBI 4.7.5 #15"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:15" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#15"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #16 -/
def rule16 : CRule where
  id := "integration.rubi_4_7_5_r16"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:16"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")]))) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205570
  description := "RUBI 4.7.5 #16"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:16" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#16"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #19 -/
def rule19 : CRule where
  id := "integration.rubi_4_7_5_r19"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .cot (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205573
  description := "RUBI 4.7.5 #19"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:19" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#19"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #20 -/
def rule20 : CRule where
  id := "integration.rubi_4_7_5_r20"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:20"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .tan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205574
  description := "RUBI 4.7.5 #20"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:20" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#20"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #23 -/
def rule23 : CRule where
  id := "integration.rubi_4_7_5_r23"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:23"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .tan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .sec (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.int 2)))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205577
  description := "RUBI 4.7.5 #23"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:23" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#23"

/-- The heads `rule23` uses, with their registered meanings. -/
noncomputable def rule23.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #25 -/
def rule25 : CRule where
  id := "integration.rubi_4_7_5_r25"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:25"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cot (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .csc (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.int 2)))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")]))) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .cot (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205579
  description := "RUBI 4.7.5 #25"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:25" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#25"

/-- The heads `rule25` uses, with their registered meanings. -/
noncomputable def rule25.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #29 -/
def rule29 : CRule where
  id := "integration.rubi_4_7_5_r29"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:29"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .tan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .cot (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.var "n")) (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2))))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.var "n"),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205583
  description := "RUBI 4.7.5 #29"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:29" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#29"

/-- The heads `rule29` uses, with their registered meanings. -/
noncomputable def rule29.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #30 -/
def rule30 : CRule where
  id := "integration.rubi_4_7_5_r30"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:30"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cot (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .tan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.var "n")) (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2))))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cot (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.var "n"),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205584
  description := "RUBI 4.7.5 #30"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:30" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#30"

/-- The heads `rule30` uses, with their registered meanings. -/
noncomputable def rule30.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #1 -/
def rule35 : CRule where
  id := "integration.rubi_4_7_5_r1"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.fn "F" (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "p")) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.fn "F" (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "p")) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "q"))))]
  independent := ["a", "b", "p", "c", "d", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 205589
  description := "RUBI 4.7.5 #1"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:1" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#1"

/-- The heads `rule35` uses, with their registered meanings. -/
noncomputable def rule35.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #2 -/
def rule36 : CRule where
  id := "integration.rubi_4_7_5_r2"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.fn "F" (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "p")) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "q"))) (.pow (.fn "H" (.args [(.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))])) (.var "r")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.fn "F" (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "p")) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "q"))) (.pow (.fn "H" (.args [(.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))])) (.var "r"))))]
  independent := ["a", "b", "p", "c", "d", "q", "e", "f", "r"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0),
    .int (.var "r"),
    .gt (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 205590
  description := "RUBI 4.7.5 #2"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:2" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#2"

/-- The heads `rule36` uses, with their registered meanings. -/
noncomputable def rule36.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #35 -/
def rule37 : CRule where
  id := "integration.rubi_4_7_5_r35"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:35"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205591
  description := "RUBI 4.7.5 #35"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:35" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#35"

/-- The heads `rule37` uses, with their registered meanings. -/
noncomputable def rule37.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #36 -/
def rule38 : CRule where
  id := "integration.rubi_4_7_5_r36"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:36"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")]))) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205592
  description := "RUBI 4.7.5 #36"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:36" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#36"

/-- The heads `rule38` uses, with their registered meanings. -/
noncomputable def rule38.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #39 -/
def rule41 : CRule where
  id := "integration.rubi_4_7_5_r39"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:39"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .cot (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205595
  description := "RUBI 4.7.5 #39"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:39" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#39"

/-- The heads `rule41` uses, with their registered meanings. -/
noncomputable def rule41.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #40 -/
def rule42 : CRule where
  id := "integration.rubi_4_7_5_r40"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:40"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .tan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205596
  description := "RUBI 4.7.5 #40"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:40" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#40"

/-- The heads `rule42` uses, with their registered meanings. -/
noncomputable def rule42.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #43 -/
def rule45 : CRule where
  id := "integration.rubi_4_7_5_r43"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:43"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205599
  description := "RUBI 4.7.5 #43"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:43" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#43"

/-- The heads `rule45` uses, with their registered meanings. -/
noncomputable def rule45.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #44 -/
def rule46 : CRule where
  id := "integration.rubi_4_7_5_r44"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:44"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .sec (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205600
  description := "RUBI 4.7.5 #44"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:44" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#44"

/-- The heads `rule46` uses, with their registered meanings. -/
noncomputable def rule46.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #45 -/
def rule47 : CRule where
  id := "integration.rubi_4_7_5_r45"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:45"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")]))) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205601
  description := "RUBI 4.7.5 #45"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:45" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#45"

/-- The heads `rule47` uses, with their registered meanings. -/
noncomputable def rule47.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #46 -/
def rule48 : CRule where
  id := "integration.rubi_4_7_5_r46"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:46"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .csc (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")]))) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205602
  description := "RUBI 4.7.5 #46"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:46" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#46"

/-- The heads `rule48` uses, with their registered meanings. -/
noncomputable def rule48.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #51 -/
def rule53 : CRule where
  id := "integration.rubi_4_7_5_r51"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:51"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .cot (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.pow (.var "x") (.var "n")) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205607
  description := "RUBI 4.7.5 #51"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:51" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#51"

/-- The heads `rule53` uses, with their registered meanings. -/
noncomputable def rule53.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #52 -/
def rule54 : CRule where
  id := "integration.rubi_4_7_5_r52"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:52"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .tan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.pow (.var "x") (.var "n")) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205608
  description := "RUBI 4.7.5 #52"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:52" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#52"

/-- The heads `rule54` uses, with their registered meanings. -/
noncomputable def rule54.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #55 -/
def rule57 : CRule where
  id := "integration.rubi_4_7_5_r55"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "d") (.pow (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))))
  result := (.app2 .add (.var "I1") (.app2 .mul (.var "d") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))),
    ("I2", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))))]
  independent := ["d", "c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205611
  description := "RUBI 4.7.5 #55"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:55" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#55"

/-- The heads `rule57` uses, with their registered meanings. -/
noncomputable def rule57.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #56 -/
def rule58 : CRule where
  id := "integration.rubi_4_7_5_r56"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "d") (.pow (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))))
  result := (.app2 .add (.var "I1") (.app2 .mul (.var "d") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))),
    ("I2", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))))]
  independent := ["d", "c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205612
  description := "RUBI 4.7.5 #56"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:56" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#56"

/-- The heads `rule58` uses, with their registered meanings. -/
noncomputable def rule58.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #59 -/
def rule64 : CRule where
  id := "integration.rubi_4_7_5_r59"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:59"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "y" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .mul (.var "q") (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "q")])) (.fn "y" (.args [(.var "x")])))))
  independent := ["q"]
  conditions := [.ne (.var "q") (.int 0),
    .ne (.fn "k" (.args [(.var "q")])) (.int 0)]
  priority := 205618
  description := "RUBI 4.7.5 #59"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:59" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#59"

/-- The heads `rule64` uses, with their registered meanings. -/
noncomputable def rule64.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 4.7.5 #60 -/
def rule65 : CRule where
  id := "integration.rubi_4_7_5_r60"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:60"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")])))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")]))) (.int (-1))))
  result := (.app2 .mul (.var "q") (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "q")])) (.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")]))))))
  independent := ["q"]
  conditions := [.ne (.var "q") (.int 0),
    .ne (.fn "k" (.args [(.var "q")])) (.int 0)]
  priority := 205619
  description := "RUBI 4.7.5 #60"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:60" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#60"

/-- The heads `rule65` uses, with their registered meanings. -/
noncomputable def rule65.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 4.7.5 #61 -/
def rule66 : CRule where
  id := "integration.rubi_4_7_5_r61"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:61"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "y" (.args [(.var "x")])) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.var "q") (.pow (.fn "y" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))
  independent := ["q", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "q") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 205620
  description := "RUBI 4.7.5 #61"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:61" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#61"

/-- The heads `rule66` uses, with their registered meanings. -/
noncomputable def rule66.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 4.7.5 #62 -/
def rule67 : CRule where
  id := "integration.rubi_4_7_5_r62"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:62"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "z" (.args [(.var "x")])))]) (.args [(.var "x")]))) (.pow (.pow (.fn "z" (.args [(.var "x")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m")))) (.int (-1)))) (.pow (.fn "y" (.args [(.var "x")])) (.var "m"))) (.pow (.fn "z" (.args [(.var "x")])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.var "q") (.app2 .mul (.pow (.fn "y" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))) (.pow (.fn "z" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))
  independent := ["q", "n", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "q") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205621
  description := "RUBI 4.7.5 #62"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:62" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#62"

/-- The heads `rule67` uses, with their registered meanings. -/
noncomputable def rule67.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 4.7.5 #63 -/
def rule68 : CRule where
  id := "integration.rubi_4_7_5_r63"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "n")]))) (.pow (.app2 .mul (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.pow (.app2 .mul (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.pow (.fn "ff" (.args [(.var "c"), (.var "d")])) (.int (-1)))) (.int (-1)))) (.app2 .mul (.var "p") (.fn "k" (.args [(.var "n")]))))) (.pow (.app2 .mul (.var "a") (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.pow (.app2 .mul (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.pow (.fn "ff" (.args [(.var "c"), (.var "d")])) (.int (-1)))) (.app2 .mul (.var "p") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.pow (.fn "ff" (.args [(.var "c"), (.var "d")])) (.int (-1)))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["a", "c", "d", "p", "n"]
  conditions := [.nint (.var "n"),
    .int (.var "p"),
    .ne (.fn "ff" (.args [(.var "c"), (.var "d")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .int (.fn "k" (.args [(.var "n")]))]
  priority := 205622
  description := "RUBI 4.7.5 #63"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:63" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#63"

/-- The heads `rule68` uses, with their registered meanings. -/
noncomputable def rule68.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #64 -/
def rule69 : CRule where
  id := "integration.rubi_4_7_5_r64"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.var "p"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "n")]))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.var "p"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.app2 .mul (.var "p") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["a", "b", "c", "d", "p", "n"]
  conditions := [.nint (.var "n"),
    .nint (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .int (.fn "k" (.args [(.var "n")]))]
  priority := 205623
  description := "RUBI 4.7.5 #64"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:64" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#64"

/-- The heads `rule69` uses, with their registered meanings. -/
noncomputable def rule69.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #8 -/
def rule74 : CRule where
  id := "integration.rubi_4_7_5_r8"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.app2 .mul (.var "b") (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "q")))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p")))))) (.var "n"))))]
  independent := ["a", "c", "d", "p", "b", "q", "n"]
  conditions := [.int (.var "n"),
    .gt (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205628
  description := "RUBI 4.7.5 #8"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:8" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#8"

/-- The heads `rule74` uses, with their registered meanings. -/
noncomputable def rule74.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #9 -/
def rule75 : CRule where
  id := "integration.rubi_4_7_5_r9"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.var "p"))) (.app2 .mul (.var "b") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.var "q")))) (.app2 .mul (.var "c") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.var "r")))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p")))))) (.app2 .mul (.var "c") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.var "p")))))) (.var "n"))))]
  independent := ["a", "d", "e", "p", "b", "q", "c", "r", "n"]
  conditions := [.int (.var "n"),
    .gt (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p"))) (.int 0),
    .gt (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.var "p"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205629
  description := "RUBI 4.7.5 #9"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:9" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#9"

/-- The heads `rule75` uses, with their registered meanings. -/
noncomputable def rule75.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #10 -/
def rule76 : CRule where
  id := "integration.rubi_4_7_5_r10"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.var "p")))) (.app2 .mul (.var "c") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.var "q")))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.app2 .mul (.int (-1)) (.var "p"))))) (.app2 .mul (.var "c") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p")))))) (.var "n"))))]
  independent := ["a", "b", "d", "e", "p", "c", "q", "n"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205630
  description := "RUBI 4.7.5 #10"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:10" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#10"

/-- The heads `rule76` uses, with their registered meanings. -/
noncomputable def rule76.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.5 #83 -/
def rule83 : CRule where
  id := "integration.release4173_4_7_5_r83"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:83"
  shape := .antiderivSubst; x := "x"
  body := (.fn "u" (.args [(.app1 .tan (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.pow (.int 2) (.int (-1)))))]))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.pow (.int 2) (.int (-1))))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  priority := 205637
  description := "Rubi 4.17.3.0 4.7.5 #83"
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#83"

/-- The heads `rule83` uses, with their registered meanings. -/
noncomputable def rule83.heads : List OSR.HeadSem := []

/-- RUBI 4.7.5 #72 -/
def listRule72 : CRule where
  id := "integration.rubi_4_7_5_r72"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:72"
  shape := .antiderivSubst; x := "x"
  body := (.fn "u" (.args [(.app1 .tan (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.pow (.int 2) (.int (-1)))))]))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.pow (.int 2) (.int (-1))))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  priority := 205644
  description := "RUBI 4.7.5 #72"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:72" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#72"

/-- The heads `listRule72` uses, with their registered meanings. -/
noncomputable def listRule72.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S4_7_5
