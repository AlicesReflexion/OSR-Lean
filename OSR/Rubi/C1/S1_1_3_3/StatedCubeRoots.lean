module

public import OSR.HeadSemantics
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.3.3: substitutions with a cube root or a fourth root

Variants with absolute values under the square roots of the result, and a variant with the cube root
of -b/a, which has a value where b/a is negative.
-/

namespace OSR.Rubi.S1_1_3_3

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.3 #28, with absolute values -/
def rule39_corrected : CRule where
  id := "integration.rubi_1_1_3_3_r28_corrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:28"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int (-1))))) (.int 2))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 4))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "x") (.int 4))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "a") (.int 0)]
  priority := 201171
  description := "RUBI 1.1.3.3 #28, with absolute values"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:28" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#28"

/-- The heads of `rule39_corrected`. -/
noncomputable def rule39_corrected.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.3 #67, with the cube root of -b/a -/
def rule43_negative_ratio : CRule where
  id := "integration.rubi_1_1_3_3_r67_negative_ratio"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:67"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 9) (.var "a")) (.pow (.app2 .mul (.var "c") (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .add (.int 4) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "x") (.int 3)))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.pow (.var "x") (.int 3))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .defined (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))),
    .ne (.var "c") (.int 0)]
  priority := 201175
  description := "RUBI 1.1.3.3 #67, with the cube root of -b/a"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:67" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#67"

/-- The heads of `rule43_negative_ratio`. -/
def rule43_negative_ratio.heads : List OSR.HeadSem := []

end OSR.Rubi.S1_1_3_3
