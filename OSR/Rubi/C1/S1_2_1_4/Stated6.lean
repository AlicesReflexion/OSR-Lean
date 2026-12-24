module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 1.2.1.4: rules with wider conditions

Variants of rules of this section whose conditions exclude fewer coefficients. -/

namespace OSR.Rubi.S1_2_1_4
open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.1.4 #8, for every -a c with a square root. -/
def rule11_complexCoefficients : CRule where
  id := "integration.rubi_1_2_1_4_r8_complex_coefficients"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "c") (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.var "c") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))))]
  independent := ["a", "c", "p", "d", "e", "f", "q"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .int (.var "q"),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "q") (.int 0),
    .defined (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))]
  priority := 201901
  description := "RUBI 1.2.1.4 #8"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q:8" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q.m#8"

/-- The heads `rule11_complexCoefficients` uses, with their registered meanings. -/
noncomputable def rule11_complexCoefficients.heads : List OSR.HeadSem := []

end OSR.Rubi.S1_2_1_4
