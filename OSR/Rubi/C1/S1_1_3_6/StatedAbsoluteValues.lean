module

public import OSR.HeadSemantics
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.3.6: a locally constant factor, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi.S1_1_3_6

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.6 #2 with absolute values: |x| and |b| -/
def rule2_corrected : CRule where
  id := "integration.rubi_1_1_3_6_r2_corrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "b")) (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.app2 .mul (.int (-1)) (.app2 .mul (.fn "k" (.args [(.var "p")])) (.var "n"))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r"))) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["g", "m", "b", "n", "p", "c", "d", "q", "e", "f", "r"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .nint (.var "p"),
    .ne (.var "b") (.int 0)]
  priority := 201292
  description := "RUBI 1.1.3.6 #2, with absolute values"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:2" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#2"

/-- The heads of `rule2_corrected`. -/
noncomputable def rule2_corrected.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.6 #31 with absolute values: |x| and |d + c x^n| -/
def rule35_corrected : CRule where
  id := "integration.rubi_1_1_3_6_r31_corrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "mn")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "q")]))))) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .mul (.fn "k" (.args [(.var "q")])) (.var "n")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "n") (.var "q"))))) (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "q")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r"))) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "n") (.var "q"))))) (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.var "q"))))]
  independent := ["m", "a", "b", "n", "p", "c", "d", "mn", "q", "e", "f", "r"]
  conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .int (.fn "k" (.args [(.var "q")])),
    .nint (.var "q")]
  priority := 201325
  description := "RUBI 1.1.3.6 #31, with absolute values"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:31" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#31"

/-- The heads of `rule35_corrected`. -/
noncomputable def rule35_corrected.heads : List OSR.HeadSem := []

end OSR.Rubi.S1_1_3_6
