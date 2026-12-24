module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.HeadSemantics

@[expose] public section

/-!
# Rubi section 1.3.1: the factors of a cubic with a double root, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi.S1_3_1

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.1 #19 with absolute values: the two linear factors of the cubic -/
def rule19_corrected : CRule where
  id := "integration.rubi_1_3_1_r19_corrected"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.app2 .add (.app2 .add (.app2 .add (.pow (.var "c") (.int 3)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "b")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.int 9) (.var "a")) (.pow (.var "d") (.int 2)))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d")))) (.var "x")))) (.var "p")) (.pow (.app1 .abs (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 9)) (.var "a")) (.var "d"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d")))) (.var "x")))) (.app2 .mul (.int 2) (.var "p")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .abs (.app2 .add (.app2 .add (.app2 .add (.pow (.var "c") (.int 3)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "b")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.int 9) (.var "a")) (.pow (.var "d") (.int 2)))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d")))) (.var "x")))) (.var "p"))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 9)) (.var "a")) (.var "d"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d")))) (.var "x")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["e", "f", "m", "a", "b", "c", "d", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.pow (.var "c") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.var "b") (.int 3))) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 18) (.var "a")) (.var "b")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 27)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d"))) (.int 0)]
  priority := 203075
  description := "RUBI 1.3.1 #19, with absolute values"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:19" "1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p.m#19"

/-- The heads of `rule19_corrected`. -/
noncomputable def rule19_corrected.heads : List OSR.HeadSem := []

end OSR.Rubi.S1_3_1
