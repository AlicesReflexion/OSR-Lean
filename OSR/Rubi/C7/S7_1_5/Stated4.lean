module

public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 7.1.5: rules with wider conditions

Variants of rules of this section whose conditions exclude fewer coefficients. -/

namespace OSR.Rubi.S7_1_5
open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 7.1.5 #7, for every d. -/
def rule13_complexCoefficients : CRule where
  id := "integration.rubi_7_1_5_r7_complex_coefficients"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m"))))]
  independent := ["f", "g", "m", "d", "e", "p", "a", "b", "c", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .or (.or (.or (.eq (.var "n") (.int 1)) (.gt (.var "p") (.int 0))) (.eq (.var "m") (.int 1))) (.eq (.var "m") (.int 2)),
    .or (.or (.or (.eq (.var "n") (.int 1)) (.gt (.var "p") (.int 0))) (.eq (.var "m") (.int 1))) (.gt (.int (-2)) (.var "p")),
    .or (.or (.or (.gt (.var "p") (.int (-1))) (.gt (.var "p") (.int 0))) (.eq (.var "m") (.int 1))) (.eq (.var "m") (.int 2)),
    .or (.or (.or (.gt (.var "p") (.int (-1))) (.gt (.var "p") (.int 0))) (.eq (.var "m") (.int 1))) (.gt (.int (-2)) (.var "p"))]
  priority := 207060
  description := "RUBI 7.1.5 #7"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:7" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n.m#7"

end OSR.Rubi.S7_1_5
