module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.4.2: a locally constant factor, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi.S1_1_4_2

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.4.2 #20 with absolute values: |x| and |a + b x^(n - j)| -/
def rule23_corrected : CRule where
  id := "integration.rubi_1_1_4_2_r20_corrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k1" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .mul (.var "j") (.var "p")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "j") (.fn "k1" (.args [(.var "p")])))))) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j"))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k1" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "j") (.var "p")))) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j"))))))) (.var "p"))))]
  independent := ["c", "m", "a", "j", "b", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .int (.fn "k1" (.args [(.var "p")])),
    .nint (.var "p")]
  priority := 201448
  description := "RUBI 1.1.4.2 #20, with absolute values"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p:20" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p.m#20"

/-- The heads of `rule23_corrected`. -/
noncomputable def rule23_corrected.heads : List OSR.HeadSem := []

end OSR.Rubi.S1_1_4_2
