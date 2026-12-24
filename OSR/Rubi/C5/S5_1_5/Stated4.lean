module

public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 5.1.5: rules with wider conditions

Variants of rules of this section whose conditions exclude fewer coefficients. -/

namespace OSR.Rubi.S5_1_5
open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 5.1.5 #13, for every d. -/
def rule25_complexCoefficients : CRule where
  id := "integration.rubi_5_1_5_r13_complex_coefficients"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m"))))]
  independent := ["f", "g", "m", "d", "e", "p", "a", "b", "c", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .or (.or (.or (.eq (.var "m") (.int 1)) (.gt (.var "p") (.int 0))) (.eq (.var "n") (.int 1))) (.eq (.var "m") (.int 2)),
    .or (.or (.or (.eq (.var "m") (.int 1)) (.gt (.var "p") (.int 0))) (.eq (.var "n") (.int 1))) (.gt (.int (-2)) (.var "p")),
    .or (.or (.or (.eq (.var "m") (.int 1)) (.gt (.var "p") (.int 0))) (.gt (.var "p") (.int (-1)))) (.eq (.var "m") (.int 2)),
    .or (.or (.or (.eq (.var "m") (.int 1)) (.gt (.var "p") (.int 0))) (.gt (.var "p") (.int (-1)))) (.gt (.int (-2)) (.var "p"))]
  priority := 206018
  description := "RUBI 5.1.5 #13"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:13" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#13"

/-- RUBI 5.1.5 #14, for every d. -/
def rule26_complexCoefficients : CRule where
  id := "integration.rubi_5_1_5_r14_complex_coefficients"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m"))))]
  independent := ["f", "g", "m", "d", "e", "p", "a", "b", "c", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .or (.or (.or (.eq (.var "m") (.int 1)) (.gt (.var "p") (.int 0))) (.eq (.var "n") (.int 1))) (.eq (.var "m") (.int 2)),
    .or (.or (.or (.eq (.var "m") (.int 1)) (.gt (.var "p") (.int 0))) (.eq (.var "n") (.int 1))) (.gt (.int (-2)) (.var "p")),
    .or (.or (.or (.eq (.var "m") (.int 1)) (.gt (.var "p") (.int 0))) (.gt (.var "p") (.int (-1)))) (.eq (.var "m") (.int 2)),
    .or (.or (.or (.eq (.var "m") (.int 1)) (.gt (.var "p") (.int 0))) (.gt (.var "p") (.int (-1)))) (.gt (.int (-2)) (.var "p"))]
  priority := 206019
  description := "RUBI 5.1.5 #14"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:14" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#14"

end OSR.Rubi.S5_1_5
