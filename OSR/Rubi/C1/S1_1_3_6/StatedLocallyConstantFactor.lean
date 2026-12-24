module

public import OSR.HeadSemantics
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 1.1.3.6: a locally constant factor taken out of the integral (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_6

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.6 #36 -/
def rule40 : CRule where
  id := "integration.rubi_1_1_3_6_r36"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e1") (.app2 .mul (.var "f1") (.pow (.var "x") (.var "n2")))) (.var "r"))) (.pow (.app2 .add (.var "e2") (.app2 .mul (.var "f2") (.pow (.var "x") (.var "n2")))) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e1") (.app2 .mul (.var "f1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "r")]))))) (.pow (.app2 .add (.var "e2") (.app2 .mul (.var "f2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "r")])))))) (.pow (.pow (.app2 .add (.app2 .mul (.var "e1") (.var "e2")) (.app2 .mul (.app2 .mul (.var "f1") (.var "f2")) (.pow (.var "x") (.var "n")))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "r")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .mul (.var "e1") (.var "e2")) (.app2 .mul (.app2 .mul (.var "f1") (.var "f2")) (.pow (.var "x") (.var "n")))) (.var "r"))))]
  independent := ["g", "m", "a", "b", "n", "p", "c", "d", "q", "e1", "f1", "n2", "r", "e2", "f2"]
  conditions := [.int (.fn "k" (.args [(.var "r")])),
    .eq (.var "n2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.var "e2") (.var "f1")) (.app2 .mul (.var "e1") (.var "f2"))) (.int 0),
    .ne (.app2 .mul (.var "f1") (.var "f2")) (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.var "e1") (.var "e2")) (.app2 .mul (.app2 .mul (.var "f1") (.var "f2")) (.pow (.var "x") (.var "n"))))]
  priority := 201330
  description := "RUBI 1.1.3.6 #36"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:36" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#36"

/-- The heads `rule40` uses, with their registered meanings. -/
noncomputable def rule40.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S1_1_3_6
