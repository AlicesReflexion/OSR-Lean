module

public import OSR.Toolkit.Statements
public import OSR.HeadSemantics
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.2.3: a locally constant factor, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi.S1_1_2_3

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.2.3 #19 with absolute values: |x| -/
def rule1_corrected : CRule where
  id := "integration.rubi_1_1_2_3_r19_corrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "p")) (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))) (.var "q"))) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.app2 .mul (.var "n") (.var "q")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.app2 .mul (.var "n") (.var "q"))))))]
  independent := ["b", "n", "p", "d", "q"]
  conditions := []
  priority := 200461
  description := "RUBI 1.1.2.3 #19, with absolute values"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:19" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m#19"

/-- The heads of `rule1_corrected`. -/
noncomputable def rule1_corrected.heads : List OSR.HeadSem := []

/-- RUBI 1.1.2.3 #26 over ℝ, with the product under one power -/
def rule9_corrected : CRule where
  id := "integration.rubi_1_1_2_3_r26_corrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 4)))) (.var "p")))]
  independent := ["a", "b", "p", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)]
  priority := 200469
  description := "RUBI 1.1.2.3 #26, corrected"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:26" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m#26"

/-- The heads of `rule9_corrected`. -/
noncomputable def rule9_corrected.heads : List OSR.HeadSem := []

end OSR.Rubi.S1_1_2_3
