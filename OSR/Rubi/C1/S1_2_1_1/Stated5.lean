module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.2.1.1 (a+b x+c x^2)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_2_1_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.1.1 #16 -/
def listRule16 : CRule where
  id := "integration.rubi_1_2_1_1_r16"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.pow (.fn "r" (.args [(.var "b"), (.var "a"), (.var "c")])) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.fn "r" (.args [(.var "b"), (.var "a"), (.var "c")])) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "b"), (.var "a"), (.var "c")]))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a"), (.var "c")])) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.fn "r" (.args [(.var "b"), (.var "a"), (.var "c")])) (.int 0),
    .eq (.pow (.fn "r" (.args [(.var "b"), (.var "a"), (.var "c")])) (.int 2)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))),
    .ne (.var "c") (.int 0)]
  priority := 201501
  description := "RUBI 1.2.1.1 #16"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:16" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m#16"

/-- The heads `listRule16` uses, with their registered meanings. -/
noncomputable def listRule16.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S1_2_1_1
