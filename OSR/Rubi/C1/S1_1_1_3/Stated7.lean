module

public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 1.1.1.3: rules with wider conditions

Variants of rules of this section whose conditions exclude fewer coefficients. -/

namespace OSR.Rubi.S1_1_1_3
open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Release 1.1.1.3 #58, for every a and c if m is an integer. -/
def rule58_complexCoefficients : CRule where
  id := "integration.release4173_1_1_1_3_r58_complex_coefficients"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "p"))))]
  independent := ["a", "b", "m", "c", "d", "n", "f", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.var "n") (.var "m"),
    .or (.int (.var "m")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "m")) (.gt (.var "c") (.int 0))]
  priority := 200161
  description := "Rubi 4.17.3.0 1.1.1.3 #58"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#58"

/-- Release 1.1.1.3 #58; over ℝ, for every a and c. -/
def rule58_realCoefficients : CRule where
  id := "integration.release4173_1_1_1_3_r58_real_coefficients"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "p"))))]
  independent := ["a", "b", "m", "c", "d", "n", "f", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.var "n") (.var "m")]
  priority := 200161
  description := "Rubi 4.17.3.0 1.1.1.3 #58"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#58"

/-- RUBI 1.1.1.3 #50, the same formula as `rule58_complexCoefficients`. -/
def listRule50_complexCoefficients : CRule :=
  { rule58_complexCoefficients with
    id := "integration.linear_linear_monomial_power_complex_coefficients"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:50"
    description := "RUBI 1.1.1.3 #50"
    provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:50" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#50" }

/-- RUBI 1.1.1.3 #50, the same formula as `rule58_realCoefficients`. -/
def listRule50_realCoefficients : CRule :=
  { rule58_realCoefficients with
    id := "integration.linear_linear_monomial_power_real_coefficients"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:50"
    description := "RUBI 1.1.1.3 #50"
    provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:50" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#50" }

end OSR.Rubi.S1_1_1_3
