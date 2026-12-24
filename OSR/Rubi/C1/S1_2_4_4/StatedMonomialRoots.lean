module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.HeadSemantics

@[expose] public section

/-!
# Rubi section 1.2.4.4: a root of a product with a power of x, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi.S1_2_4_4

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.4.4 #8 with absolute values: |x| and |a + b x^(n-q) + c x^(2 (n-q))| -/
def rule14_corrected : CRule where
  id := "integration.rubi_1_2_4_4_r8_corrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "j"))))) (.pow (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "r")))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1))))) (.app2 .root (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))))) (.int 2))) (.pow (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1))))) (.app2 .root (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))))) (.int 2))) (.int (-1)))))]
  independent := ["m", "A", "B", "j", "a", "q", "b", "n", "c", "r"]
  conditions := [.eq (.var "j") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))),
    .eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))]
  priority := 203051
  description := "RUBI 1.2.4.4 #8, with absolute values"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:8" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#8"

/-- The heads of `rule14_corrected`. -/
noncomputable def rule14_corrected.heads : List OSR.HeadSem := []

end OSR.Rubi.S1_2_4_4
