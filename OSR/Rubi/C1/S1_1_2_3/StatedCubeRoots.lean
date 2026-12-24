module

public import OSR.HeadSemantics
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.2.3: substitutions with a cube root or a fourth root

Variants with absolute values under the square roots of the result, and variants for any cube root of a parameter.
-/

namespace OSR.Rubi.S1_1_2_3

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.3 #21, with absolute values -/
def rule32_corrected : CRule where
  id := "integration.rubi_1_1_3_3_r21_corrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.int 2))) (.pow (.var "x") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 4))) (.pow (.var "a") (.int (-1)))))) (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 4))))) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200491
  description := "RUBI 1.1.3.3 #21, with absolute values"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:21" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#21"
  excluded := [.var "x"]

/-- The heads of `rule32_corrected`. -/
noncomputable def rule32_corrected.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.3 #23, with absolute values -/
def rule34_corrected : CRule where
  id := "integration.rubi_1_1_3_3_r23_corrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:23"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.int 2)) (.pow (.app2 .mul (.int 2) (.var "x")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")) (.pow (.var "a") (.int (-1))))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1)))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.int 2)))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200493
  description := "RUBI 1.1.3.3 #23, with absolute values"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:23" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#23"
  excluded := [.var "x"]

/-- The heads of `rule34_corrected`. -/
noncomputable def rule34_corrected.heads : List OSR.HeadSem := []

end OSR.Rubi.S1_1_2_3
