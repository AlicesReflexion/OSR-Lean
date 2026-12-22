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

/-! # Rubi section 4.5.1.3: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_1_3

section
open OSR OSR.Calculus

/-- Rubi 4.17.3.0, section 4.5.1.3, source ordinal 1. -/
def rule1 : CRule where
  id := "integration.release4173_4_5_1_3_r1"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m:1"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "p")) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))))]
  independent := ["a", "b", "e", "f", "m", "p"]
  conditions := [(.int (.var "m")), (.eq (.var "m") (.var "p"))]
  priority := 4449
  description := "Rubi 4.17.3.0 4.5.1.3 #1"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m:1", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m#1", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.5.1.3, source ordinal 2. -/
def rule2 : CRule where
  id := "integration.release4173_4_5_1_3_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m:2"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "g", "m", "p"]
  conditions := [(.int (.var "m"))]
  priority := 4450
  description := "Rubi 4.17.3.0 4.5.1.3 #2"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m:2", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end

section
open OSR OSR.Calculus

/-- Rubi 4.17.3.0, section 4.5.1.3, source ordinal 5. -/
def rule5 : CRule where
  id := "integration.release4173_4_5_1_3_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m:5"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "m")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 4453
  description := "Rubi 4.17.3.0 4.5.1.3 #5"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m:5", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.5.1.3 #3 -/
def rule4 : CRule where
  id := "integration.rubi_4_5_1_3_r3"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m:3"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int (-1)) (.var "x")) (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.int 1) (.var "x")) (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.pow (.pow (.var "x") (.app2 .add (.var "p") (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["a", "b", "e", "f", "m", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 19095
  description := "RUBI 4.5.1.3 #3"
  provenance := Toolkit.Statements.Helpers.integrationRec194_migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m:3" "4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m#3"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.1.3 #2 -/
def rule3 : CRule where
  id := "integration.rubi_4_5_1_3_r2"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "f") (.pow (.var "b") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))))) (.pow (.pow (.var "x") (.app2 .add (.var "p") (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["e", "f", "p", "a", "b", "m"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 205095
  description := "RUBI 4.5.1.3 #2"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m:2" "4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m#2"

/-- RUBI 4.5.1.3 #6 -/
def rule7 : CRule where
  id := "integration.rubi_4_5_1_3_r6"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))))]
  independent := ["g", "e", "f", "p", "a", "b", "m"]
  priority := 205099
  description := "RUBI 4.5.1.3 #6"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m:6" "4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m#6"

end

end OSR.Rubi.S4_5_1_3
