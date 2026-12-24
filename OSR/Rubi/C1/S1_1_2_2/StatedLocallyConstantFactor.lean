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

/-! # Rubi section 1.1.2.2: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_2

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.2 #24 -/
def rule10 : CRule where
  id := "integration.rubi_1_1_3_2_r24"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.var "x")) (.int 2)) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 5) (.pow (.int 4) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.var "x")) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.int (-1))))) (.app2 .mul (.int 5) (.pow (.int 4) (.int (-1)))))) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.int (-1)))))]
  priority := 200430
  description := "RUBI 1.1.3.2 #24"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:24" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#24"

noncomputable def rule10.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.2 #45 -/
def rule22 : CRule where
  id := "integration.rubi_1_1_3_2_r45"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.var "x")) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.var "x")) (.int 2)) (.pow (.app2 .root (.var "x") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .root (.var "x") (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.defined (.app1 .ln (.var "c")),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 11963
  description := "RUBI 1.1.3.2 #45"
  provenance := Toolkit.Statements.Helpers.integrationRec166_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:45" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#45"

noncomputable def rule22.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.2 #42 -/
def rule19 : CRule where
  id := "integration.rubi_1_1_3_2_r42"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.var "x")) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.defined (.app1 .ln (.var "b")),
    .ne (.var "b") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.int (-1)))))]
  priority := 200439
  description := "RUBI 1.1.3.2 #42"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:42" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#42"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S1_1_2_2
