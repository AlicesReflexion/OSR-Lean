module

public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 1.1.1.2: rules with wider conditions

Variants of rules of this section whose conditions exclude fewer coefficients. -/

namespace OSR.Rubi.S1_1_1_2
open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Release 1.1.1.2 #2, for every b if m is an integer. -/
def rule2_complexCoefficients : CRule where
  id := "integration.release4173_1_1_1_2_r2_complex_coefficients"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "m")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.var "n")))))]
  independent := ["u", "a", "b", "m", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .or (.int (.var "m")) (.gt (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.int 0)),
    .ne (.var "d") (.int 0)]
  priority := 200040
  description := "Rubi 4.17.3.0 1.1.1.2 #2"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#2"

end OSR.Rubi.S1_1_1_2
