module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 1.1.3.2: rules with wider conditions

Variants of rules of this section whose conditions exclude fewer coefficients. -/

namespace OSR.Rubi.S1_1_3_2
open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.2 #32, for a and b that need not be positive over ℂ. -/
def rule32_complexCoefficients : CRule where
  id := "integration.rubi_1_1_3_2_r32_complex_coefficients"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "a") (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "a") (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.app2 .mul (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.app2 .mul (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.var "x"))) (.app2 .mul (.pow (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .root (.var "a") (.int 2)) (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)]
  priority := 201061
  description := "RUBI 1.1.3.2 #32"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:32" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#32"

/-- RUBI 1.1.3.2 #22, without a sign condition on b/a. -/
def rule25_complexCoefficients : CRule where
  id := "integration.rubi_1_1_3_2_r22_complex_coefficients"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.app2 .mul (.int 5) (.pow (.int 4) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 3)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 4)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 3)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 4)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 4)))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.app2 .mul (.int 5) (.pow (.int 4) (.int (-1))))) (.int (-1)))))]
  independent := ["m", "a", "b"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1)))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201055
  description := "RUBI 1.1.3.2 #22"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:22" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#22"

/-- RUBI 1.1.3.2 #99, for every quotient b/a with a square root other than 0. -/
def rule50_complexCoefficients : CRule where
  id := "integration.rubi_1_1_3_2_r99_complex_coefficients"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:99"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 4)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .root (.int 3) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 2))) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .root (.int 3) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int 2))) (.pow (.var "x") (.int 4)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.int 0)]
  priority := 201077
  description := "RUBI 1.1.3.2 #99"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:99" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#99"

/-- The heads `rule50_complexCoefficients` uses, with their registered meanings. -/
noncomputable def rule50_complexCoefficients.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.2 #34, for every quotient b/a with a square root other than 0. -/
def rule52_complexCoefficients : CRule where
  id := "integration.rubi_1_1_3_2_r34_complex_coefficients"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.int 0)]
  priority := 201078
  description := "RUBI 1.1.3.2 #34"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:34" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#34"

end OSR.Rubi.S1_1_3_2
