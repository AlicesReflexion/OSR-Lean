module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.1.3: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3_1_3

section
open OSR OSR.Calculus

/-- Rubi 4.17.3.0, section 4.3.1.3, source ordinal 3. -/
def rule3 : CRule where
  id := "integration.release4173_4_3_1_3_r3"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.1.3 (d sin)^m (a+b tan)^n.m:3"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "m", "n"]
  conditions := [(.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))), (.int (.var "n")), (.gt (.int 0) (.var "n")), (.or (.gt (.int 5) (.var "m")) (.eq (.var "m") (.int 5))), (.or (.gt (.int 5) (.var "m")) (.eq (.var "n") (.int (-1)))), (.or (.gt (.var "n") (.int (-4))) (.eq (.var "m") (.int 5))), (.or (.gt (.var "n") (.int (-4))) (.eq (.var "n") (.int (-1))))]
  priority := 4091
  description := "Rubi 4.17.3.0 4.3.1.3 #3"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.1.3 (d sin)^m (a+b tan)^n.m:3", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.3 Tangent/4.3.1.3 (d sin)^m (a+b tan)^n.m#3", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.3.1.3, source ordinal 5. -/
def rule5 : CRule where
  id := "integration.release4173_4_3_1_3_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.1.3 (d sin)^m (a+b tan)^n.m:5"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["a", "b", "e", "f", "m", "n", "p"]
  conditions := [(.int (.var "n"))]
  priority := 4093
  description := "Rubi 4.17.3.0 4.3.1.3 #5"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.1.3 (d sin)^m (a+b tan)^n.m:5", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.3 Tangent/4.3.1.3 (d sin)^m (a+b tan)^n.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.3.1.3, source ordinal 6. -/
def rule6 : CRule where
  id := "integration.release4173_4_3_1_3_r6"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.1.3 (d sin)^m (a+b tan)^n.m:6"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["a", "b", "e", "f", "m", "n", "p"]
  conditions := [(.int (.var "n"))]
  priority := 4094
  description := "Rubi 4.17.3.0 4.3.1.3 #6"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.1.3 (d sin)^m (a+b tan)^n.m:6", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.3 Tangent/4.3.1.3 (d sin)^m (a+b tan)^n.m#6", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.3.1.3 #1 -/
def rule1 : CRule where
  id := "integration.rubi_4_3_1_3_r1"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.3 (d sin)^m (a+b tan)^n:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.var "x")) (.var "n"))) (.pow (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2))) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["a", "b", "e", "f", "n", "m"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19304
  description := "RUBI 4.3.1.3 #1"
  provenance := Toolkit.Statements.Helpers.integrationRec195_migrated "rubi:4 Trig functions/4.3 Tangent/4.3.1.3 (d sin)^m (a+b tan)^n:1" "4 Trig functions/4.3 Tangent/4.3.1.3 (d sin)^m (a+b tan)^n.m#1"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.3.1.3 #2 -/
def rule2 : CRule where
  id := "integration.rubi_4_3_1_3_r2"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.3 (d sin)^m (a+b tan)^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["e", "f", "m", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 204732
  description := "RUBI 4.3.1.3 #2"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.1.3 (d sin)^m (a+b tan)^n:2" "4 Trig functions/4.3 Tangent/4.3.1.3 (d sin)^m (a+b tan)^n.m#2"

end

end OSR.Rubi.S4_3_1_3
