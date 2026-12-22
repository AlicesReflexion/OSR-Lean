module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.5.7 (d trig)^m (a+b (c sec)^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_5_7

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.5.7 #18 -/
def rule3 : CRule where
  id := "integration.rubi_4_5_7_r18"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:18"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["b", "e", "f", "p"]
  conditions := [.nint (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 205344
  description := "RUBI 4.5.7 #18"
  provenance := migratedList "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:18" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#18"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := []

/-- RUBI 4.5.7 #19 -/
def rule6 : CRule where
  id := "integration.rubi_4_5_7_r19"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "n"))) (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["b", "e", "f", "n", "p"]
  conditions := [.nint (.var "p"),
    .int (.var "n"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0),
    .int (.fn "k" (.args [(.var "p")]))]
  priority := 205347
  description := "RUBI 4.5.7 #19"
  provenance := migratedList "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:19" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#19"

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := []

/-- RUBI 4.5.7 #20 -/
def rule9 : CRule where
  id := "integration.rubi_4_5_7_r20"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:20"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.var "b")) (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "p"]
  conditions := [.ne (.app2 .add (.var "a") (.var "b")) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205350
  description := "RUBI 4.5.7 #20"
  provenance := migratedList "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:20" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#20"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := []

/-- RUBI 4.5.7 #21 -/
def rule10 : CRule where
  id := "integration.rubi_4_5_7_r21"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:21"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 4))) (.pow (.var "x") (.int 4)))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "p"]
  conditions := [.int (.app2 .mul (.int 2) (.var "p")),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205351
  description := "RUBI 4.5.7 #21"
  provenance := migratedList "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:21" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#21"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := []

/-- RUBI 4.5.7 #22 -/
def rule11 : CRule where
  id := "integration.rubi_4_5_7_r22"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:22"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "n", "p"]
  conditions := [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .gt (.var "p") (.int (-2)),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205352
  description := "RUBI 4.5.7 #22"
  provenance := migratedList "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:22" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#22"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := []

/-- RUBI 4.5.7 #23 -/
def rule13 : CRule where
  id := "integration.rubi_4_5_7_r23"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:23"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .add (.var "m") (.int 1))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205354
  description := "RUBI 4.5.7 #23"
  provenance := migratedList "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:23" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#23"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := []

/-- RUBI 4.5.7 #24 -/
def rule14 : CRule where
  id := "integration.rubi_4_5_7_r24"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:24"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x")) (.var "n")))) (.var "p"))) (.pow (.pow (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x")) (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.var "n"),
    .int (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205355
  description := "RUBI 4.5.7 #24"
  provenance := migratedList "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:24" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#24"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := []

/-- RUBI 4.5.7 #25 -/
def rule15 : CRule where
  id := "integration.rubi_4_5_7_r25"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:25"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "f") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.app2 .mul (.var "c") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x")) (.var "n")))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .or (.or (.gt (.var "m") (.int 0)) (.eq (.var "n") (.int 2))) (.eq (.var "n") (.int 4)),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205356
  description := "RUBI 4.5.7 #25"
  provenance := migratedList "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:25" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#25"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := []

/-- RUBI 4.5.7 #32 -/
def rule19 : CRule where
  id := "integration.rubi_4_5_7_r32"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "f") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x")) (.var "n")))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p")))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.var "n"),
    .int (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205360
  description := "RUBI 4.5.7 #32"
  provenance := migratedList "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:32" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#32"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := []

/-- RUBI 4.5.7 #26 -/
def rule20 : CRule where
  id := "integration.rubi_4_5_7_r26"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:26"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.app2 .mul (.var "c") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x")) (.var "n")))) (.var "p"))) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .or (.or (.or (.or (.gt (.var "m") (.int 0)) (.eq (.var "n") (.int 2))) (.eq (.var "n") (.int 4))) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "n"))),
    .or (.or (.or (.or (.gt (.var "m") (.int 0)) (.eq (.var "n") (.int 2))) (.eq (.var "n") (.int 4))) (.int (.var "p"))) (.int (.var "p")),
    .or (.or (.or (.or (.gt (.var "m") (.int 0)) (.eq (.var "n") (.int 2))) (.eq (.var "n") (.int 4))) (.gt (.var "p") (.int 0))) (.int (.app2 .mul (.int 2) (.var "n"))),
    .or (.or (.or (.or (.gt (.var "m") (.int 0)) (.eq (.var "n") (.int 2))) (.eq (.var "n") (.int 4))) (.gt (.var "p") (.int 0))) (.int (.var "p")),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205361
  description := "RUBI 4.5.7 #26"
  provenance := migratedList "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:26" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#26"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := []

/-- RUBI 4.5.7 #27 -/
def rule21 : CRule where
  id := "integration.rubi_4_5_7_r27"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:27"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "d") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x")) (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["d", "e", "f", "m", "b", "p"]
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205362
  description := "RUBI 4.5.7 #27"
  provenance := migratedList "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:27" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#27"

/-- The heads `rule21` uses, with their registered meanings. -/
noncomputable def rule21.heads : List OSR.HeadSem := []

/-- RUBI 4.5.7 #28 -/
def rule22 : CRule where
  id := "integration.rubi_4_5_7_r28"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:28"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "d") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["d", "e", "f", "m", "a", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .or (.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.eq (.var "n") (.int 2)),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205363
  description := "RUBI 4.5.7 #28"
  provenance := migratedList "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:28" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#28"

/-- The heads `rule22` uses, with their registered meanings. -/
noncomputable def rule22.heads : List OSR.HeadSem := []

/-- RUBI 4.5.7 #29 -/
def rule27 : CRule where
  id := "integration.rubi_4_5_7_r29"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:29"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205368
  description := "RUBI 4.5.7 #29"
  provenance := migratedList "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:29" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#29"

/-- The heads `rule27` uses, with their registered meanings. -/
noncomputable def rule27.heads : List OSR.HeadSem := []

/-- RUBI 4.5.7 #30 -/
def rule28 : CRule where
  id := "integration.rubi_4_5_7_r30"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:30"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205369
  description := "RUBI 4.5.7 #30"
  provenance := migratedList "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:30" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#30"

/-- The heads `rule28` uses, with their registered meanings. -/
noncomputable def rule28.heads : List OSR.HeadSem := []

/-- RUBI 4.5.7 #31 -/
def rule29 : CRule where
  id := "integration.rubi_4_5_7_r31"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:31"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .nint (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205370
  description := "RUBI 4.5.7 #31"
  provenance := migratedList "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:31" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#31"

/-- The heads `rule29` uses, with their registered meanings. -/
noncomputable def rule29.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S4_5_7
