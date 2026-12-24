module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.HeadSemantics

@[expose] public section

/-!
# Rubi section 1.2.1.4: the power of a multiple of x, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi.S1_2_1_4List

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.1.4 #104 with absolute values: |x| -/
def listRule104_corrected : CRule where
  id := "integration.rubi_1_2_1_4_r104_corrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:104"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "g") (.var "x")) (.var "n"))) (.pow (.pow (.app1 .abs (.var "x")) (.var "n")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "g") (.var "x")) (.var "n"))) (.pow (.pow (.app1 .abs (.var "x")) (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "n")) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["g", "n", "a", "c", "p", "d", "e"]
  conditions := []
  excluded := [(.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "x")))]
  priority := 202032
  description := "RUBI 1.2.1.4 #104, with absolute values"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:104" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#104"

/-- The heads of `listRule104_corrected`. -/
noncomputable def listRule104_corrected.heads : List OSR.HeadSem := []

end OSR.Rubi.S1_2_1_4List
