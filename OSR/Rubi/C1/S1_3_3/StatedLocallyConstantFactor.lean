module

public import OSR.HeadSemantics
public import OSR.Calculus
public import OSR.Expr
public import OSR.Rubi.Stated.Common
public import OSR.Rule

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.3: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_3_3

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.3.3 #16 -/
def rule21 : CRule where
  id := "integration.rubi_1_3_3_r16"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.var "p")) (.var "Fx"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.var "p")) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "p") (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "p") (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))) (.var "Fx")))]
  independent := ["a", "r", "b", "s", "p", "Fx"]
  conditions := [.ne (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r"))) (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r"))))))]
  priority := 203114
  description := "RUBI 1.3.3 #16"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:16" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#16"

noncomputable def rule21.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S1_3_3
