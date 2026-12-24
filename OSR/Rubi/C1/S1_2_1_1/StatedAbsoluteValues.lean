module

public import OSR.HeadSemantics
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.2.1.1: a locally constant factor, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi.S1_2_1_1

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.1.1 #3 with absolute values: |b/2 + c x| -/
def rule3_corrected : CRule where
  id := "integration.release4173_1_2_1_1_r3_corrected"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m:3"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.var "x")))) (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.var "x")))) (.app2 .mul (.int 2) (.var "p"))))]
  independent := ["a", "b", "c", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 201472
  description := "Rubi 4.17.3.0 1.2.1.1 #3, with absolute values"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m#3"

/-- The heads of `rule3_corrected`. -/
noncomputable def rule3_corrected.heads : List OSR.HeadSem := []

end OSR.Rubi.S1_2_1_1
