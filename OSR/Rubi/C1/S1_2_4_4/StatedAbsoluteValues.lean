module

public import OSR.HeadSemantics
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule

@[expose] public section

/-!
# Rubi section 1.2.4.4: a locally constant factor, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi.S1_2_4_4

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.4.4 #9 with absolute values: |x| and |a + b x^(k - j) + c x^(2 (k - j))| -/
def rule17_corrected : CRule where
  id := "integration.rubi_1_2_4_4_r9_corrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "q"))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "k")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "k")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.var "j")))))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "j") (.var "p"))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "j")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "j")))))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "j"))))))) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "j") (.var "p")))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "j")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "j")))))))) (.var "p"))))]
  independent := ["m", "A", "B", "q", "a", "j", "b", "k", "c", "n", "p"]
  conditions := [.eq (.var "q") (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "j"))),
    .eq (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.var "j"))),
    .nint (.var "p")]
  priority := 203052
  description := "RUBI 1.2.4.4 #9, with absolute values"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:9" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#9"

end OSR.Rubi.S1_2_4_4
