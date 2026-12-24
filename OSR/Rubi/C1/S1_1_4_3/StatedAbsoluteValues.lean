module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.4.3: a locally constant factor, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi.S1_1_4_3

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.4.3 #9 with absolute values: |x| and |a + b x^n| -/
def rule9_corrected : CRule where
  id := "integration.rubi_1_1_4_3_r9_corrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "jn")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "j") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k1" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .mul (.var "j") (.var "p")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "j") (.fn "k1" (.args [(.var "p")])))))) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k1" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "j") (.var "p")))) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))))]
  independent := ["e", "m", "a", "j", "b", "jn", "p", "c", "d", "n", "q"]
  conditions := [.eq (.var "jn") (.app2 .add (.var "j") (.var "n")),
    .int (.fn "k" (.args [(.var "m")])),
    .int (.fn "k1" (.args [(.var "p")])),
    .nint (.var "p")]
  priority := 201458
  description := "RUBI 1.1.4.3 #9, with absolute values"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q:9" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q.m#9"

/-- The heads of `rule9_corrected`. -/
noncomputable def rule9_corrected.heads : List OSR.HeadSem := []

end OSR.Rubi.S1_1_4_3
