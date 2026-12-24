module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_2

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.2 #21 -/
def rule23 : CRule where
  id := "integration.rubi_1_1_3_2_r21"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.app2 .mul (.int 5) (.pow (.int 4) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 4))) (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.int 3)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 4))) (.int (-1))))) (.app2 .mul (.int 5) (.pow (.int 4) (.int (-1)))))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.var "x")]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 4))) (.int (-1)))))]
  priority := 201053
  description := "RUBI 1.1.3.2 #21"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:21" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#21"

noncomputable def rule23.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.2 #82 -/
def rule106 : CRule where
  id := "integration.rubi_1_1_3_2_r82"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:82"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  independent := ["c", "m", "a1", "b1", "n", "p", "a2", "b2"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .ne (.app2 .mul (.var "b1") (.var "b2")) (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]
  priority := 201130
  description := "RUBI 1.1.3.2 #82"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:82" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#82"

/-- The heads `rule106` uses, with their registered meanings. -/
noncomputable def rule106.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.2 #38 -/
def rule56 : CRule where
  id := "integration.rubi_1_1_3_2_r38"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 4))) (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.int 3)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 4))) (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.defined (.app1 .ln (.var "b")),
    .ne (.var "b") (.int 0),
    .ne (.var "a") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 4))) (.int (-1)))))]
  priority := 201082
  description := "RUBI 1.1.3.2 #38"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:38" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#38"

/-- The heads `rule56` uses, with their registered meanings. -/
noncomputable def rule56.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S1_1_3_2
