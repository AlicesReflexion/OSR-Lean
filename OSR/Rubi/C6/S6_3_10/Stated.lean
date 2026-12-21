module

public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule

@[expose] public section
noncomputable section

/-! # Rubi section 6.3.10: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_3_10

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 6.3.10 #1 -/
def rule1 : CRule where
  id := "integration.rubi_6_3_10_r1"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.10 (c+d x)^m (a+b tanh)^n:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "n"))))]
  independent := ["u0", "u1", "m", "a", "b", "v0", "v1", "n"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0)]
  priority := 206718
  description := "RUBI 6.3.10 #1"
  provenance := migrated "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.10 (c+d x)^m (a+b tanh)^n:1" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.10 (c+d x)^m (a+b tanh)^n.m#1"

/-- RUBI 6.3.10 #2 -/
def rule2 : CRule where
  id := "integration.rubi_6_3_10_r2"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.10 (c+d x)^m (a+b tanh)^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "n"))))]
  independent := ["u0", "u1", "m", "a", "b", "v0", "v1", "n"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0)]
  priority := 206719
  description := "RUBI 6.3.10 #2"
  provenance := migrated "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.10 (c+d x)^m (a+b tanh)^n:2" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.10 (c+d x)^m (a+b tanh)^n.m#2"

end

end OSR.Rubi.S6_3_10
