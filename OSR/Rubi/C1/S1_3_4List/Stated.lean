module

public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.4List: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_3_4List

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.3.4 #41 -/
def listRule41 : CRule where
  id := "integration.rubi_1_3_4_r41"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.var "q"))))]
  independent := ["z0", "z1", "m", "u0", "u1", "u2", "p", "v0", "v1", "v2", "q"]
  conditions := [.ne (.var "z1") (.int 0),
    .ne (.var "u2") (.int 0),
    .or (.ne (.var "u0") (.int 0)) (.ne (.var "u1") (.int 0)),
    .ne (.var "v2") (.int 0),
    .or (.ne (.var "v0") (.int 0)) (.ne (.var "v1") (.int 0))]
  priority := 203117
  description := "RUBI 1.3.4 #41"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:41" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#41"

end

end OSR.Rubi.S1_3_4List
