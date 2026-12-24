module

public import OSR.HeadSemantics
public import OSR.Rubi.C3.S3_1_2.StatedLocallyConstantFactor

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.2: a locally constant factor over ℝ

The power that is taken out has the base `|x|`, so that it has a real value for negative `x` too. -/

namespace OSR.Rubi.S3_1_2

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 3.1.2 #12 with the power of an absolute value. -/
def rule12_real_form : CRule where
  id := "integration.rubi_3_1_2_r12_real_form"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d1") (.pow (.var "x") (.var "q1"))) (.var "m1")) (.pow (.app2 .mul (.var "d2") (.pow (.var "x") (.var "q2"))) (.var "m2"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d1") (.pow (.var "x") (.var "q1"))) (.var "m1")) (.pow (.app2 .mul (.var "d2") (.pow (.var "x") (.var "q2"))) (.var "m2"))) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .mul (.var "m1") (.var "q1")) (.app2 .mul (.var "m2") (.var "q2")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .mul (.var "m1") (.var "q1")) (.app2 .mul (.var "m2") (.var "q2")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d1", "d2", "m1", "m2", "n", "p", "q1", "q2"]
  conditions := []
  priority := 11906
  description := "RUBI 3.1.2 #12"
  provenance := Toolkit.Statements.Helpers.integrationRec162_migrated "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:12" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#12"

/-- The heads `rule12_real_form` uses, with their registered meanings. -/
noncomputable def rule12_real_form.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S3_1_2
