module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.2.1: a locally constant factor, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi.S1_1_2_1

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.2.1 #3 with absolute values: |x| and |b| -/
def rule1_corrected : CRule where
  id := "integration.rubi_1_1_2_1_r3_corrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p:3"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "b")) (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.int (-2)) (.fn "k" (.args [(.var "p")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))))]
  independent := ["b", "p"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .nint (.var "p"),
    .ne (.var "b") (.int 0)]
  priority := 200388
  description := "RUBI 1.1.2.1 #3, with absolute values"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p:3" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m#3"

/-- The heads of `rule1_corrected`. -/
noncomputable def rule1_corrected.heads : List OSR.HeadSem := []

end OSR.Rubi.S1_1_2_1
