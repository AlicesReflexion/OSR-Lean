module

public import OSR.HeadSemantics
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.3.4: substitutions with a cube root or a fourth root

Variants with absolute values under the square roots of the result, and variants for any cube root of a parameter.
-/

namespace OSR.Rubi.S1_1_3_4

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.4 #83, for any cube root q of b/a -/
def rule51_any_root : CRule where
  id := "integration.rubi_1_1_3_4_r83_any_root"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:83"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.var "x") (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "q") (.int 2))) (.pow (.app2 .mul (.int 3) (.var "d")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "q") (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "q")) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))),
  ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.pow (.var "x") (.int 3)))) (.int (-1)))))]
  substs := [("I2", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.var "q") (.var "x"))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .mul (.var "a") (.pow (.var "q") (.int 3))) (.var "b"),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 201241
  description := "RUBI 1.1.3.4 #83, for any cube root q of b/a"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:83" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#83"

end OSR.Rubi.S1_1_3_4
