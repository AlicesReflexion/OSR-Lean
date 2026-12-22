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

/-! # Rubi section 4.1.0.2: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_0_2

section
open OSR OSR.Calculus

/-- Rubi 4.17.3.0, section 4.1.0.2, source ordinal 11. -/
def rule11 : CRule where
  id := "integration.release4173_4_1_0_2_r11"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:11"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 2)))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 2)) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  independent := ["a", "b", "e", "f", "m", "n"]
  conditions := [(.gt (.int (-1)) (.var "m")), (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n"))),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 3163
  description := "Rubi 4.17.3.0 4.1.0.2 #11"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:11", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#11", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.1.0.2, source ordinal 20. -/
def rule20 : CRule where
  id := "integration.release4173_4_1_0_2_r20"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:20"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2)))))]
  independent := ["a", "b", "e", "f", "m", "n"]
  conditions := [(.gt (.int (-1)) (.var "n")), (.or (.gt (.var "m") (.int 1)) (.eq (.var "m") (.int 1))), (.or (.gt (.var "m") (.int 1)) (.eq (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))))), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n"))),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 3172
  description := "Rubi 4.17.3.0 4.1.0.2 #20"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:20", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#20", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.1.0.2, source ordinal 21. -/
def rule21 : CRule where
  id := "integration.release4173_4_1_0_2_r21"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:21"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2)))))]
  independent := ["a", "b", "e", "f", "m", "n"]
  conditions := [(.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n"))),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 3173
  description := "Rubi 4.17.3.0 4.1.0.2 #21"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:21", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#21", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.1.0.2, source ordinal 22. -/
def rule22 : CRule where
  id := "integration.release4173_4_1_0_2_r22"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:22"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.var "m")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "e", "f", "m", "n"]
  conditions := [(.gt (.var "n") (.int 1)), (.or (.gt (.int (-1)) (.var "m")) (.eq (.var "m") (.int (-1)))), (.or (.gt (.int (-1)) (.var "m")) (.eq (.var "n") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n"))),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 3174
  description := "Rubi 4.17.3.0 4.1.0.2 #22"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:22", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#22", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.1.0.2, source ordinal 23. -/
def rule23 : CRule where
  id := "integration.release4173_4_1_0_2_r23"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:23"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "e", "f", "m", "n"]
  conditions := [(.gt (.var "n") (.int 1)), (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n"))),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 3175
  description := "Rubi 4.17.3.0 4.1.0.2 #23"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:23", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#23", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.1.0.2, source ordinal 24. -/
def rule24 : CRule where
  id := "integration.release4173_4_1_0_2_r24"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:24"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  independent := ["a", "b", "e", "f", "m", "n"]
  conditions := [(.or (.gt (.int (-1)) (.var "m")) (.eq (.var "m") (.int (-1)))), (.or (.gt (.int (-1)) (.var "m")) (.eq (.var "n") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))))), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n"))),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 3176
  description := "Rubi 4.17.3.0 4.1.0.2 #24"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:24", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#24", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.1.0.2, source ordinal 25. -/
def rule25 : CRule where
  id := "integration.release4173_4_1_0_2_r25"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:25"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  independent := ["a", "b", "e", "f", "m", "n"]
  conditions := [(.or (.gt (.var "m") (.int 1)) (.eq (.var "m") (.int 1))), (.or (.gt (.var "m") (.int 1)) (.eq (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))), (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n"))),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 3177
  description := "Rubi 4.17.3.0 4.1.0.2 #25"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m:25", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#25", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.0.2 #1 -/
def rule1 : CRule where
  id := "integration.rubi_4_1_0_2_r1"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:1"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1))))
  independent := ["a", "b", "e", "f", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 12903
  description := "RUBI 4.1.0.2 #1"
  provenance := Toolkit.Statements.Helpers.integrationRec174_migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:1" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.0.2 #25 -/
def rule27 : CRule where
  id := "integration.rubi_4_1_0_2_r25"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .root (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2))) (.pow (.app2 .root (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .root (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))]
  independent := ["b", "e", "f"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 13551
  description := "RUBI 4.1.0.2 #25"
  provenance := Toolkit.Statements.Helpers.integrationRec177_migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:25" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#25"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.0.2 #15 -/
def rule17 : CRule where
  id := "integration.rubi_4_1_0_2_r15"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "m")) (.int (-1))))
  independent := ["a", "b", "e", "f", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 13741
  description := "RUBI 4.1.0.2 #15"
  provenance := Toolkit.Statements.Helpers.integrationRec178_migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:15" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#15"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.0.2 #2 -/
def rule2 : CRule where
  id := "integration.rubi_4_1_0_2_r2"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.pow (.var "x") (.var "n")) (.int (-1)))))]
  substs := [("I1", (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19041
  description := "RUBI 4.1.0.2 #2"
  provenance := Toolkit.Statements.Helpers.integrationRec194_migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:2" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#2"

end

section
open Calculus

/-- RUBI 4.1.0.2, Toolkit.Statements.Helpers.integrationRecovered_source rule 24 (OSR legacy ID). -/
def rule26_source : CRule where
  id := "integration.source_4_1_0_2_r24"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:24"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.Helpers.integrationRecovered_mul (.app1 .sec (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x")))) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (.app1 .tan (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v
    "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x"))))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_z (-1))))
  result := (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_root (.app1 .sin (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x")))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_root (.app1
    .cos (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x")))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (.app1 .tan (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f")
    (Toolkit.Statements.Helpers.integrationRecovered_v "x"))))) (Toolkit.Statements.Helpers.integrationRecovered_z 2))) (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))) (Toolkit.Statements.Helpers.integrationRecovered_v "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 1) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_root (.app1 .cos (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x"))))
    (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_root (.app1 .sin (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x")))) (Toolkit.Statements.Helpers.integrationRecovered_z 2))) (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))))]
  independent := ["b", "e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 103157
  description := "RUBI 4.1.0.2, source rule 24 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:24"
    "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#24" "4.16.1"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.0.2 #3 -/
def rule5 : CRule where
  id := "integration.rubi_4_1_0_2_r3"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 2)))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.gt (.var "n") (.int 1),
    .or (.gt (.int (-1)) (.var "m")) (.eq (.var "m") (.int (-1))),
    .or (.gt (.int (-1)) (.var "m")) (.eq (.var "n") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203797
  description := "RUBI 4.1.0.2 #3"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:3" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#3"

/-- RUBI 4.1.0.2 #4 -/
def rule6 : CRule where
  id := "integration.rubi_4_1_0_2_r4"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.gt (.var "n") (.int 1),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n")),
    .or (.ge (.int 1) (.var "m")) (.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203798
  description := "RUBI 4.1.0.2 #4"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:4" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#4"

/-- RUBI 4.1.0.2 #5 -/
def rule7 : CRule where
  id := "integration.rubi_4_1_0_2_r5"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.pow (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .root (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.pow (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "e", "f", "b"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203799
  description := "RUBI 4.1.0.2 #5"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:5" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#5"

/-- RUBI 4.1.0.2 #6 -/
def rule8 : CRule where
  id := "integration.rubi_4_1_0_2_r6"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2)))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .gt (.var "m") (.int 1),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203800
  description := "RUBI 4.1.0.2 #6"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:6" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#6"

/-- RUBI 4.1.0.2 #7 -/
def rule9 : CRule where
  id := "integration.rubi_4_1_0_2_r7"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2)))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n")),
    .or (.ne (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (.ne (.var "m") (.int 1)),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203801
  description := "RUBI 4.1.0.2 #7"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:7" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#7"

/-- RUBI 4.1.0.2 #8 -/
def rule10 : CRule where
  id := "integration.rubi_4_1_0_2_r8"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "m") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.or (.gt (.var "m") (.int 1)) (.eq (.var "m") (.int 1)),
    .or (.gt (.var "m") (.int 1)) (.eq (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203802
  description := "RUBI 4.1.0.2 #8"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:8" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#8"

/-- RUBI 4.1.0.2 #10 -/
def rule12 : CRule where
  id := "integration.rubi_4_1_0_2_r10"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "a") (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.var "n"))) (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")) (.int (-1)))))]
  independent := ["a", "e", "f", "m", "n"]
  conditions := [.int (.var "n"),
    .nint (.var "m")]
  priority := 203804
  description := "RUBI 4.1.0.2 #10"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:10" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#10"

/-- RUBI 4.1.0.2 #11 -/
def rule13 : CRule where
  id := "integration.rubi_4_1_0_2_r11"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.var "n"))) (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")) (.int (-1)))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.nint (.var "n"),
    .or (.or (.int (.var "m")) (.eq (.var "m") (.int 1))) (.int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.int (.var "m")) (.eq (.var "m") (.int 1))) (.int (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.int (.var "m")) (.eq (.var "n") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))))) (.int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.int (.var "m")) (.eq (.var "n") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))))) (.int (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.gt (.int 0) (.var "m")) (.eq (.var "m") (.int 1))) (.int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.gt (.int 0) (.var "m")) (.eq (.var "m") (.int 1))) (.int (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.gt (.int 0) (.var "m")) (.eq (.var "n") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))))) (.int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.gt (.int 0) (.var "m")) (.eq (.var "n") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))))) (.int (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203805
  description := "RUBI 4.1.0.2 #11"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:11" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#11"

/-- RUBI 4.1.0.2 #12 -/
def rule14 : CRule where
  id := "integration.rubi_4_1_0_2_r12"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.var "n"))) (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")) (.int (-1)))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.nint (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203806
  description := "RUBI 4.1.0.2 #12"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:12" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#12"

/-- RUBI 4.1.0.2 #14 -/
def rule16 : CRule where
  id := "integration.rubi_4_1_0_2_r14"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m")))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.nint (.var "m"),
    .nint (.var "n")]
  priority := 203808
  description := "RUBI 4.1.0.2 #14"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:14" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#14"

/-- RUBI 4.1.0.2 #16 -/
def rule18 : CRule where
  id := "integration.rubi_4_1_0_2_r16"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:16"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.int (-1)) (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))))]
  substs := [("I1", (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .or (.or (.nint (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.ge (.int 0) (.var "m"))) (.ge (.var "m") (.app2 .add (.var "n") (.int 1))),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .eq (.var "b") (.int 1)]
  priority := 203810
  description := "RUBI 4.1.0.2 #16"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:16" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#16"

/-- RUBI 4.1.0.2 #17 -/
def rule19 : CRule where
  id := "integration.rubi_4_1_0_2_r17"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:17"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "n")) (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))))]
  substs := [("I1", (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["e", "f", "m", "b", "n"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .or (.or (.nint (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.int 0) (.var "n"))) (.ge (.var "n") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203811
  description := "RUBI 4.1.0.2 #17"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:17" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#17"

/-- RUBI 4.1.0.2 #26 -/
def rule28 : CRule where
  id := "integration.rubi_4_1_0_2_r26"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "m") (.var "n"))) (.int (-1)))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.int (.app2 .add (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203820
  description := "RUBI 4.1.0.2 #26"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:26" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#26"

end

end OSR.Rubi.S4_1_0_2
