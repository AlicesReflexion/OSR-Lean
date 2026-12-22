module

public import OSR.HeadSemantics
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.12 (e x)^m (a+b sin(c+d x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_1_12

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.12 #93 -/
def rule85 : CRule where
  id := "integration.rubi_4_1_12_r93"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:93"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "k" (.args [(.var "n")])) (.pow (.pow (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.fn "k" (.args [(.var "n")])) (.var "n")))))))) (.var "p")) (.app2 .mul (.pow (.var "x") (.app2 .add (.fn "k" (.args [(.var "n")])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.app2 .mul (.var "h") (.pow (.var "x") (.fn "k" (.args [(.var "n")]))))) (.var "m")))))]
  substs := [("I1", (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "n")])) (.int (-1))))))]
  independent := ["g", "h", "m", "a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.fn "k" (.args [(.var "n")])),
    .gt (.fn "k" (.args [(.var "n")])) (.int 0),
    .or (.nrat (.var "n")) (.eq (.fn "k" (.args [(.var "n")])) (.fn "k1" (.args [(.var "n")]))),
    .ne (.fn "k1" (.args [(.var "n")])) (.int 0),
    .or (.nrat (.var "n")) (.eq (.fn "k1" (.args [(.var "n")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")]))),
    .ne (.var "h") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 204641
  description := "RUBI 4.1.12 #93"
  provenance := migratedList "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:93" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#93"

/-- The heads `rule85` uses, with their registered meanings. -/
noncomputable def rule85.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 4.1.12 #94 -/
def rule86 : CRule where
  id := "integration.rubi_4_1_12_r94"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:94"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "k" (.args [(.var "n")])) (.pow (.pow (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.fn "k" (.args [(.var "n")])) (.var "n")))))))) (.var "p")) (.app2 .mul (.pow (.var "x") (.app2 .add (.fn "k" (.args [(.var "n")])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.app2 .mul (.var "h") (.pow (.var "x") (.fn "k" (.args [(.var "n")]))))) (.var "m")))))]
  substs := [("I1", (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "n")])) (.int (-1))))))]
  independent := ["g", "h", "m", "a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.fn "k" (.args [(.var "n")])),
    .gt (.fn "k" (.args [(.var "n")])) (.int 0),
    .or (.nrat (.var "n")) (.eq (.fn "k" (.args [(.var "n")])) (.fn "k1" (.args [(.var "n")]))),
    .ne (.fn "k1" (.args [(.var "n")])) (.int 0),
    .or (.nrat (.var "n")) (.eq (.fn "k1" (.args [(.var "n")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")]))),
    .ne (.var "h") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 204642
  description := "RUBI 4.1.12 #94"
  provenance := migratedList "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:94" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#94"

/-- The heads `rule86` uses, with their registered meanings. -/
noncomputable def rule86.heads : List OSR.HeadSem := [OSR.Heads.denominator]

end

end OSR.Rubi.S4_1_12
