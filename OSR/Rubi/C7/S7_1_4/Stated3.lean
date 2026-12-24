module

public import OSR.HeadSemantics
public import OSR.Heads.Hypergeometric2F1
public import OSR.Heads.HypergeometricPFQ
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S7_1_4

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 7.1.4 #19 -/
def rule22 : CRule where
  id := "integration.rubi_7_1_4_r19"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:19"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x")))))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.int 1) (.var "m")) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.int 3) (.var "m")) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.app2 .add (.int 1) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))), (.app2 .add (.int 1) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))), (.app2 .add (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))), (.app2 .add (.int 2) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))), (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))]))))
  independent := ["f", "m", "a", "b", "c", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .nint (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 207036
  description := "RUBI 7.1.4 #19"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:19" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m#19"

/-- The heads `rule22` uses, with their registered meanings. -/
noncomputable def rule22.heads : List OSR.HeadSem := [OSR.Heads.hypergeometricPFQ, OSR.Heads.hypergeometric2F1]

end

end OSR.Rubi.S7_1_4
