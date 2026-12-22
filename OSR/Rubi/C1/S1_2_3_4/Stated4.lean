module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_2_3_4

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.3.4 #21 -/
def rule15 : CRule where
  id := "integration.rubi_1_2_3_4_r21"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.var "p"))) (.pow (.var "x") (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1))))))) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1))))))) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.fn "r" (.args [(.var "m"), (.var "n")]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1))))))) (.app2 .add (.var "q") (.int 1))) (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.var "p"))) (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 1))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1)))) (.int 1))) (.pow (.var "x") (.var "n")))))))))]
  independent := ["m", "d", "e", "n", "q", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.fn "r" (.args [(.var "m"), (.var "n")])),
    .ge (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 0),
    .gt (.var "n") (.fn "r" (.args [(.var "m"), (.var "n")])),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202824
  description := "RUBI 1.2.3.4 #21"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:21" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#21"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := []

/-- RUBI 1.2.3.4 #22 -/
def rule16 : CRule where
  id := "integration.rubi_1_2_3_4_r22"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.var "p"))) (.pow (.var "x") (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1))))))) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1))))))) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.fn "r" (.args [(.var "m"), (.var "n")]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1))))))) (.app2 .add (.var "q") (.int 1))) (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.var "p"))) (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 1))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1)))) (.int 1))) (.pow (.var "x") (.var "n")))))))))]
  independent := ["m", "d", "e", "n", "q", "a", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.fn "r" (.args [(.var "m"), (.var "n")])),
    .ge (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 0),
    .gt (.var "n") (.fn "r" (.args [(.var "m"), (.var "n")])),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202825
  description := "RUBI 1.2.3.4 #22"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:22" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#22"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := []

/-- RUBI 1.2.3.4 #23 -/
def rule17 : CRule where
  id := "integration.rubi_1_2_3_4_r23"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.var "p"))) (.pow (.var "x") (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1))))))) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.app2 .mul (.int 2) (.var "p")))) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")]))))) (.pow (.var "n") (.int (-1)))) (.int 1)))) (.pow (.var "e") (.app2 .mul (.int 2) (.var "p")))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")]))))) (.pow (.var "n") (.int (-1)))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.var "p"))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")]))))))) (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 1))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1)))) (.int 1))) (.pow (.var "x") (.var "n")))))))))]
  independent := ["m", "d", "e", "n", "q", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .int (.fn "r" (.args [(.var "m"), (.var "n")])),
    .ge (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 0),
    .gt (.var "n") (.fn "r" (.args [(.var "m"), (.var "n")])),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202826
  description := "RUBI 1.2.3.4 #23"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:23" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#23"

/-- The heads `rule17` uses, with their registered meanings. -/
noncomputable def rule17.heads : List OSR.HeadSem := []

/-- RUBI 1.2.3.4 #24 -/
def rule18 : CRule where
  id := "integration.rubi_1_2_3_4_r24"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.var "p"))) (.pow (.var "x") (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1))))))) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.app2 .mul (.int 2) (.var "p")))) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")]))))) (.pow (.var "n") (.int (-1)))) (.int 1)))) (.pow (.var "e") (.app2 .mul (.int 2) (.var "p")))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")]))))) (.pow (.var "n") (.int (-1)))))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.var "p"))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")]))))))) (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 1))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1)))) (.int 1))) (.pow (.var "x") (.var "n")))))))))]
  independent := ["m", "d", "e", "n", "q", "a", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .gt (.int 0) (.var "m"),
    .int (.fn "r" (.args [(.var "m"), (.var "n")])),
    .ge (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 0),
    .gt (.var "n") (.fn "r" (.args [(.var "m"), (.var "n")])),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202827
  description := "RUBI 1.2.3.4 #24"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:24" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#24"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := []

/-- RUBI 1.2.3.4 #88 -/
def rule98 : CRule where
  id := "integration.rubi_1_2_3_4_r88"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:88"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "v1") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))]
  independent := ["u0", "u1", "m", "d", "e", "v0", "v1", "n", "q", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .mul (.var "u0") (.var "v1")) (.app2 .mul (.var "u1") (.var "v0")),
    .ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202907
  description := "RUBI 1.2.3.4 #88"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:88" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#88"

/-- The heads `rule98` uses, with their registered meanings. -/
noncomputable def rule98.heads : List OSR.HeadSem := []

/-- RUBI 1.2.3.4 #89 -/
def rule99 : CRule where
  id := "integration.rubi_1_2_3_4_r89"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:89"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "v1") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))]
  independent := ["u0", "u1", "m", "d", "e", "v0", "v1", "n", "q", "a", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .mul (.var "u0") (.var "v1")) (.app2 .mul (.var "u1") (.var "v0")),
    .ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202908
  description := "RUBI 1.2.3.4 #89"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:89" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#89"

/-- The heads `rule99` uses, with their registered meanings. -/
noncomputable def rule99.heads : List OSR.HeadSem := []

/-- RUBI 1.2.3.4 #89 for an integer `m` or a positive quotient `u1 / v1`. -/
def rule99_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_4_r89_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:89"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "v1") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))]
  independent := ["u0", "u1", "m", "d", "e", "v0", "v1", "n", "q", "a", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .mul (.var "u0") (.var "v1")) (.app2 .mul (.var "u1") (.var "v0")),
    .ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .or (.int (.var "m")) (.gt (.app2 .mul (.var "u1") (.pow (.var "v1") (.int (-1)))) (.int 0))]
  priority := 202908
  description := "RUBI 1.2.3.4 #89"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:89" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#89"

/-- The heads `rule99_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule99_nondegenerate.heads : List OSR.HeadSem := rule99.heads

end

end OSR.Rubi.S1_2_3_4
