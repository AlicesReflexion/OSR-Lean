module

public import OSR.HeadSemantics
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.2.3.2: a locally constant factor, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi.S1_2_3_2

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.3.2 #27 with absolute values: |x| and |b + a x^n + c x^(2 n)| -/
def rule38_corrected : CRule where
  id := "integration.rubi_1_2_3_2_r27_corrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "mn")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .mul (.fn "k" (.args [(.var "p")])) (.var "n")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "n") (.var "p"))))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "n") (.var "p"))))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))) (.var "p"))))]
  independent := ["m", "a", "b", "mn", "c", "n", "p"]
  conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .int (.fn "k" (.args [(.var "p")])),
    .nint (.var "p")]
  priority := 202731
  description := "RUBI 1.2.3.2 #27, with absolute values"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:27" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m#27"

/-- The heads of `rule38_corrected`. -/
noncomputable def rule38_corrected.heads : List OSR.HeadSem := []

/-- RUBI 1.2.3.2 #5 with absolute values: |1 + 2 c x^n/b| -/
def listRule5_corrected : CRule where
  id := "integration.rubi_1_2_3_2_r5_corrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n"))) (.pow (.var "b") (.int (-1)))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.int (-2)) (.fn "k" (.args [(.var "p")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n"))) (.pow (.var "b") (.int (-1)))))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["d", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.fn "k" (.args [(.var "p")])),
    .nint (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 202736
  description := "RUBI 1.2.3.2 #5, with absolute values"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:5" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m#5"

/-- The heads of `listRule5_corrected`. -/
noncomputable def listRule5_corrected.heads : List OSR.HeadSem := []

end OSR.Rubi.S1_2_3_2
