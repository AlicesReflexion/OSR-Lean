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

/-- RUBI 4.5.7 #1 -/
def rule1 : CRule where
  id := "integration.rubi_4_5_7_r1"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.pow (.var "b") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "e", "f", "p"]
  conditions := [.eq (.app2 .add (.var "a") (.var "b")) (.int 0),
    .int (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205342
  description := "RUBI 4.5.7 #1"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:1" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#1"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := []

/-- RUBI 4.5.7 #2 -/
def rule2 : CRule where
  id := "integration.rubi_4_5_7_r2"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.var "p"))))]
  independent := ["a", "b", "e", "f", "p"]
  conditions := [.eq (.app2 .add (.var "a") (.var "b")) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205343
  description := "RUBI 4.5.7 #2"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:2" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#2"

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := []

/-- RUBI 4.5.7 #3 -/
def rule4 : CRule where
  id := "integration.rubi_4_5_7_r3"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:3"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "n") (.var "p"))))]
  independent := ["b", "c", "e", "f", "n", "p"]
  conditions := [.nint (.var "p"),
    .int (.fn "k" (.args [(.var "p")])),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205345
  description := "RUBI 4.5.7 #3"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:3" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#3"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := []

/-- RUBI 4.5.7 #5 -/
def rule7 : CRule where
  id := "integration.rubi_4_5_7_r5"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["b", "c", "e", "f", "n", "p"]
  conditions := [.nint (.var "p"),
    .nint (.var "n"),
    .int (.fn "k" (.args [(.var "p")])),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 205348
  description := "RUBI 4.5.7 #5"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:5" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#5"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := []

/-- RUBI 4.5.7 #10 -/
def rule18 : CRule where
  id := "integration.rubi_4_5_7_r10"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.pow (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))))]
  independent := ["d", "e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.nint (.var "m"),
    .int (.fn "k" (.args [(.var "m")])),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205359
  description := "RUBI 4.5.7 #10"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:10" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#10"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := []

/-- RUBI 4.5.7 #14 -/
def rule26 : CRule where
  id := "integration.rubi_4_5_7_r14"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.pow (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))))]
  independent := ["d", "e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.nint (.var "m"),
    .int (.fn "k" (.args [(.var "m")])),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205367
  description := "RUBI 4.5.7 #14"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:14" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#14"

/-- The heads `rule26` uses, with their registered meanings. -/
noncomputable def rule26.heads : List OSR.HeadSem := []

/-- RUBI 4.5.7 #15 -/
def rule30 : CRule where
  id := "integration.rubi_4_5_7_r15"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p"))))]
  independent := ["e", "f", "m", "a", "b", "n", "p"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .int (.var "p")]
  priority := 205371
  description := "RUBI 4.5.7 #15"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:15" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#15"

/-- The heads `rule30` uses, with their registered meanings. -/
noncomputable def rule30.heads : List OSR.HeadSem := []

/-- RUBI 4.5.7 #17 -/
def rule32 : CRule where
  id := "integration.rubi_4_5_7_r17"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))))]
  independent := ["d", "e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.nint (.var "m"),
    .int (.fn "k" (.args [(.var "m")])),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205373
  description := "RUBI 4.5.7 #17"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:17" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#17"

/-- The heads `rule32` uses, with their registered meanings. -/
noncomputable def rule32.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S4_5_7
