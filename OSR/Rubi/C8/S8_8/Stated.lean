module

public import OSR.HeadSemantics
public import OSR.Heads.PolyLog
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.8 Polylogarithm function: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S8_8

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.8 #1 -/
def rule2 : CRule where
  id := "integration.rubi_8_8_r1"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:1"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "p")) (.var "q")) (.var "I1")))
  integrals := [("I1", (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))])))]
  independent := ["n", "a", "b", "p", "q"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208016
  description := "RUBI 8.8 #1"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:1" "8 Special functions/8.8 Polylogarithm function.m#1"

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 8.8 #2 -/
def rule3 : CRule where
  id := "integration.rubi_8_8_r2"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:2"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))) (.pow (.app2 .mul (.var "p") (.var "q")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "p") (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))])))]
  independent := ["n", "a", "b", "p", "q"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208017
  description := "RUBI 8.8 #2"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:2" "8 Special functions/8.8 Polylogarithm function.m#2"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 8.8 #3 -/
def rule4 : CRule where
  id := "integration.rubi_8_8_r3"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:3"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))
  result := (.var "I1")
  integrals := [("I1", (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))])))]
  independent := ["n", "a", "b", "p", "q"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208018
  description := "RUBI 8.8 #3"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:3" "8 Special functions/8.8 Polylogarithm function.m#3"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 8.8 #4 -/
def rule5 : CRule where
  id := "integration.rubi_8_8_r4"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))])) (.pow (.app2 .mul (.var "e") (.var "p")) (.int (-1))))
  independent := ["n", "c", "a", "b", "p", "d", "e"]
  conditions := [.eq (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.var "a") (.var "e")),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 208019
  description := "RUBI 8.8 #4"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:4" "8 Special functions/8.8 Polylogarithm function.m#4"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 8.8 #5 -/
def rule6 : CRule where
  id := "integration.rubi_8_8_r5"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))])) (.pow (.app2 .mul (.var "p") (.var "q")) (.int (-1))))
  independent := ["n", "a", "b", "p", "q"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208020
  description := "RUBI 8.8 #5"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:5" "8 Special functions/8.8 Polylogarithm function.m#5"

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 8.8 #6 -/
def rule7 : CRule where
  id := "integration.rubi_8_8_r6"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "p")) (.var "q")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))))]
  independent := ["d", "m", "n", "a", "b", "p", "q"]
  conditions := [.ne (.var "m") (.int (-1)),
    .gt (.var "n") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208021
  description := "RUBI 8.8 #6"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:6" "8 Special functions/8.8 Polylogarithm function.m#6"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 8.8 #7 -/
def rule8 : CRule where
  id := "integration.rubi_8_8_r7"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "p")) (.var "q")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "p") (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))))]
  independent := ["d", "m", "n", "a", "b", "p", "q"]
  conditions := [.ne (.var "m") (.int (-1)),
    .gt (.int (-1)) (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208022
  description := "RUBI 8.8 #7"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:7" "8 Special functions/8.8 Polylogarithm function.m#7"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 8.8 #8 -/
def rule9 : CRule where
  id := "integration.rubi_8_8_r8"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))))]
  independent := ["d", "m", "n", "a", "b", "p", "q"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208023
  description := "RUBI 8.8 #8"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:8" "8 Special functions/8.8 Polylogarithm function.m#8"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 8.8 #9 -/
def rule10 : CRule where
  id := "integration.rubi_8_8_r9"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "m")))) (.var "r")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.fn "p" (.args [(.var "x")])))) (.var "q")))]))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "m")))) (.var "r")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.fn "p" (.args [(.var "x")])))) (.var "q")))]))) (.pow (.app2 .mul (.fn "p" (.args [(.var "x")])) (.var "q")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "r")) (.pow (.app2 .mul (.fn "p" (.args [(.var "x")])) (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "m")))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.fn "p" (.args [(.var "x")])))) (.var "q")))]))) (.pow (.var "x") (.int (-1)))))]
  independent := ["c", "m", "r", "n", "a", "b", "q"]
  conditions := [.gt (.var "r") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208024
  description := "RUBI 8.8 #9"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:9" "8 Special functions/8.8 Polylogarithm function.m#9"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 8.8 #10 -/
def rule11 : CRule where
  id := "integration.rubi_8_8_r10"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:10"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))]))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))]))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "p")) (.var "I1"))) (.app2 .mul (.app2 .mul (.var "a") (.var "p")) (.var "I2")))
  integrals := [("I1", (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))]))),
    ("I2", (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["n", "c", "a", "b", "p"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208025
  description := "RUBI 8.8 #10"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:10" "8 Special functions/8.8 Polylogarithm function.m#10"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 8.8 #11 -/
def rule12 : CRule where
  id := "integration.rubi_8_8_r11"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x")))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["c", "a", "b", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.var "e")) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  priority := 208026
  description := "RUBI 8.8 #11"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:11" "8 Special functions/8.8 Polylogarithm function.m#11"

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 8.8 #12 -/
def rule13 : CRule where
  id := "integration.rubi_8_8_r12"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["c", "a", "b", "d", "e"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.var "e")) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 208027
  description := "RUBI 8.8 #12"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:12" "8 Special functions/8.8 Polylogarithm function.m#12"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 8.8 #13 -/
def rule14 : CRule where
  id := "integration.rubi_8_8_r13"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["d", "e", "m", "c", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  priority := 208028
  description := "RUBI 8.8 #13"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:13" "8 Special functions/8.8 Polylogarithm function.m#13"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 8.8 #14 -/
def rule16 : CRule where
  id := "integration.rubi_8_8_r14"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "a") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "x") (.app2 .add (.var "m") (.int 1)))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))]))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "p") (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "b") (.var "m"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))])) (.app2 .mul (.app2 .add (.pow (.var "a") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "x") (.app2 .add (.var "m") (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))))]
  independent := ["m", "n", "c", "a", "b", "p"]
  conditions := [.gt (.var "n") (.int 0),
    .int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208029
  description := "RUBI 8.8 #14"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:14" "8 Special functions/8.8 Polylogarithm function.m#14"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 8.8 #14 for `a ≠ 0`. -/
def rule16_nondegenerate : CRule where
  id := "integration.rubi_8_8_r14_nondegenerate"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "a") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "x") (.app2 .add (.var "m") (.int 1)))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))]))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "p") (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "b") (.var "m"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))])) (.app2 .mul (.app2 .add (.pow (.var "a") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "x") (.app2 .add (.var "m") (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))))]
  independent := ["m", "n", "c", "a", "b", "p"]
  conditions := [.gt (.var "n") (.int 0),
    .int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 208029
  description := "RUBI 8.8 #14"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:14" "8 Special functions/8.8 Polylogarithm function.m#14"

/-- The heads `rule16_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule16_nondegenerate.heads : List OSR.HeadSem := rule16.heads

/-- RUBI 8.8 #15 -/
def rule17 : CRule where
  id := "integration.rubi_8_8_r15"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]))) (.app2 .mul (.var "b") (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x"))))) (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))),
    ("I2", (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])) (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))))]
  independent := ["g", "h", "f", "d", "e", "n", "c", "a", "b"]
  conditions := [.ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  offCutComplex := [(.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 208030
  description := "RUBI 8.8 #15"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:15" "8 Special functions/8.8 Polylogarithm function.m#15"

/-- The heads `rule17` uses, with their registered meanings. -/
noncomputable def rule17.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 8.8 #16 -/
def rule18 : CRule where
  id := "integration.rubi_8_8_r16"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.var "e") (.var "x")))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))]))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))])) (.int 2))) (.pow (.int 2) (.int (-1))))
  independent := ["e", "c"]
  conditions := [.eq (.app2 .add (.var "c") (.var "e")) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 208031
  description := "RUBI 8.8 #16"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:16" "8 Special functions/8.8 Polylogarithm function.m#16"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 8.8 #17 -/
def rule19 : CRule where
  id := "integration.rubi_8_8_r17"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.var "e") (.var "x")))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))]))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "g") (.var "I1")) (.app2 .mul (.var "h") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))])) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.var "e") (.var "x")))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))]))) (.pow (.var "x") (.int (-1)))))]
  independent := ["g", "h", "e", "c"]
  conditions := [.eq (.app2 .add (.var "c") (.var "e")) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 208032
  description := "RUBI 8.8 #17"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:17" "8 Special functions/8.8 Polylogarithm function.m#17"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 8.8 #18 -/
def rule20 : CRule where
  id := "integration.rubi_8_8_r18"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h")) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x"))))) (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))),
    ("I2", (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])) (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))))]
  independent := ["m", "g", "h", "f", "d", "e", "n", "c", "a", "b"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  offCutComplex := [(.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 208033
  description := "RUBI 8.8 #18"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:18" "8 Special functions/8.8 Polylogarithm function.m#18"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 8.8 #23 -/
def rule21 : CRule where
  id := "integration.rubi_8_8_r23"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:23"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "I1") (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]))) (.app2 .mul (.var "b") (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h")) (.var "n")) (.var "I3")))
  integrals := [("I1", (.fn "Px" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x"))))) (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))),
    ("I3", (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])) (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))))]
  independent := ["g", "h", "f", "d", "e", "n", "c", "a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  offCutComplex := [(.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 208034
  description := "RUBI 8.8 #23"
  provenance := migratedList "rubi:8 Special functions/8.8 Polylogarithm function:23" "8 Special functions/8.8 Polylogarithm function.m#23"

/-- The heads `rule21` uses, with their registered meanings. -/
noncomputable def rule21.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.polyLog]

/-- RUBI 8.8 #19 -/
def rule22 : CRule where
  id := "integration.rubi_8_8_r19"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.var "e") (.var "x"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.app2 .add (.app2 .mul (.int (-1)) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))])) (.var "I1")) (.var "I2"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.var "e") (.var "x")))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))]))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.fn "Px" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.app2 .add (.app2 .mul (.int (-1)) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))]))) (.pow (.var "x") (.app2 .add (.app2 .mul (.int (-1)) (.var "m")) (.app2 .mul (.int (-1)) (.int 1))))))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.var "e") (.var "x"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))]))))]
  independent := ["m", "g", "h", "e", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .eq (.app2 .add (.var "c") (.var "e")) (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.app2 .add (.app2 .mul (.int (-1)) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))])) (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 208035
  description := "RUBI 8.8 #19"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:19" "8 Special functions/8.8 Polylogarithm function.m#19"

/-- The heads `rule22` uses, with their registered meanings. -/
noncomputable def rule22.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.polyLog]

/-- RUBI 8.8 #24 -/
def rule23 : CRule where
  id := "integration.rubi_8_8_r24"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:24"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "I1") (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]))) (.app2 .mul (.var "b") (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h")) (.var "n")) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")])))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x"))))) (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))),
    ("I3", (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])) (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))))]
  independent := ["m", "g", "h", "f", "d", "e", "n", "c", "a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "m"),
    .ne (.var "m") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  offCutComplex := [(.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 208036
  description := "RUBI 8.8 #24"
  provenance := migratedList "rubi:8 Special functions/8.8 Polylogarithm function:24" "8 Special functions/8.8 Polylogarithm function.m#24"

/-- The heads `rule23` uses, with their registered meanings. -/
noncomputable def rule23.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.polyLog]

/-- RUBI 8.8 #20 -/
def rule24 : CRule where
  id := "integration.rubi_8_8_r20"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]))))]
  independent := ["m", "g", "h", "f", "d", "e", "n", "c", "a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "m") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208037
  description := "RUBI 8.8 #20"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:20" "8 Special functions/8.8 Polylogarithm function.m#20"

/-- The heads `rule24` uses, with their registered meanings. -/
noncomputable def rule24.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.polyLog]

/-- RUBI 8.8 #21 -/
def rule25 : CRule where
  id := "integration.rubi_8_8_r21"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:21"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "d") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")))]))
  result := (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "d") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")))])) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.app1 .ln (.var "F"))) (.int (-1))))
  independent := ["n", "d", "F", "c", "a", "b", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 208038
  description := "RUBI 8.8 #21"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:21" "8 Special functions/8.8 Polylogarithm function.m#21"

/-- The heads `rule25` uses, with their registered meanings. -/
noncomputable def rule25.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 8.8 #22 -/
def rule26 : CRule where
  id := "integration.rubi_8_8_r22"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "d") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "d") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "d") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")))]))))]
  independent := ["e", "f", "m", "n", "d", "F", "c", "a", "b", "p"]
  conditions := [.gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 208039
  description := "RUBI 8.8 #22"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:22" "8 Special functions/8.8 Polylogarithm function.m#22"

/-- The heads `rule26` uses, with their registered meanings. -/
noncomputable def rule26.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

end

end OSR.Rubi.S8_8
