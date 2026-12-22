module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_2_4_2

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.2.4.2 #4 -/
def rule4 : CRule where
  id := "integration.release4173_1_2_4_2_r4"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p.m:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "r")))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1))))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.int 2))) (.pow (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.var "q")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.int 2)) (.int (-1)))))]
  independent := ["m", "a", "q", "b", "n", "c", "r"]
  conditions := [.eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
    .gt (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.int 0),
    .or (.or (.or (.or (.eq (.var "m") (.int 1)) (.eq (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0))) (.eq (.var "m") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.eq (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.eq (.var "m") (.app2 .mul (.int 5) (.pow (.int 2) (.int (-1))))),
    .or (.eq (.var "m") (.int 1)) (.eq (.var "n") (.int 3)),
    .or (.eq (.var "m") (.int 1)) (.eq (.var "q") (.int 1)),
    .or (.or (.or (.or (.eq (.var "n") (.int 3)) (.eq (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0))) (.eq (.var "m") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.eq (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.eq (.var "m") (.app2 .mul (.int 5) (.pow (.int 2) (.int (-1))))),
    .eq (.var "n") (.int 3),
    .or (.eq (.var "n") (.int 3)) (.eq (.var "q") (.int 1)),
    .or (.or (.or (.or (.eq (.var "q") (.int 2)) (.eq (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0))) (.eq (.var "m") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.eq (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.eq (.var "m") (.app2 .mul (.int 5) (.pow (.int 2) (.int (-1))))),
    .or (.eq (.var "q") (.int 2)) (.eq (.var "n") (.int 3)),
    .or (.eq (.var "q") (.int 2)) (.eq (.var "q") (.int 1)),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 203011
  description := "Rubi 4.17.3.0 1.2.4.2 #4"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p.m#4"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S1_2_4_2
