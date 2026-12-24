module

public import OSR.HeadSemantics
public import OSR.Heads.EllipticPi
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_2_2_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.2.3 #98 -/
def rule85 : CRule where
  id := "integration.rubi_1_2_2_3_r98"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:98"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .root (.var "a") (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.head ⟨"rubi1", "EllipticPi"⟩ (.args [(.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "d") (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2))) (.int (-1)))), (.app1 .arcsin (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x"))), (.int (-1))])))
  independent := ["d", "e", "a", "c"]
  conditions := [.ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.int 0),
    .gt (.var "a") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.pow (.var "d") (.int (-1))))]
  priority := 202361
  description := "RUBI 1.2.2.3 #98"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:98" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#98"

/-- The heads `rule85` uses, with their registered meanings. -/
noncomputable def rule85.heads : List OSR.HeadSem := [OSR.Heads.ellipticPi]

end

end OSR.Rubi.S1_2_2_3
