module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.Statements.IntegrationRec180
public import OSR.Toolkit.Statements.Lp40HyperRules
public import OSR.Toolkit.Statements.Lp44HyperRules

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.1: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_1

section
open OSR OSR.Calculus

/-- Rubi 7.3.1, release cell 6. -/
def rule6 : CRule where
  id := "integration.release4173_7_3_1_r6"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m:6"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp40HyperRules_pow (Toolkit.Statements.lp40HyperRules_add (.var "a") (Toolkit.Statements.lp40HyperRules_mul (.var "b") (Toolkit.Statements.lp40HyperRules_atanh (Toolkit.Statements.lp40HyperRules_pow (Toolkit.Statements.lp40HyperRules_mul (.var "c") (Toolkit.Statements.lp40HyperRules_pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",(Toolkit.Statements.lp40HyperRules_pow (Toolkit.Statements.lp40HyperRules_add (.var "a") (Toolkit.Statements.lp40HyperRules_mul (.var "b") (Toolkit.Statements.lp40HyperRules_atanh (Toolkit.Statements.lp40HyperRules_mul (Toolkit.Statements.lp40HyperRules_pow (.var "x") (Toolkit.Statements.lp40HyperRules_mul (.int (-1)) (.var "n"))) (Toolkit.Statements.lp40HyperRules_pow (.var "c") (.int (-1))))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (1)), .int (.var "n"), .gt (.int (0)) (.var "n")]
  priority := 6532
  description := "Rubi 7.3.1 cell 6 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp40HyperRules_revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m#6", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

abbrev atanh := Expr.app1 .arctanh

/-- Rubi 7.3.1, release cell 1. -/
def rule1 : CRule where
  id := "integration.release4173_7_3_1_r1"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m:1"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp44HyperRules_pow (Toolkit.Statements.lp44HyperRules_add (.var "a") (Toolkit.Statements.lp44HyperRules_mul (.var "b") (atanh (Toolkit.Statements.lp44HyperRules_mul (.var "c") (Toolkit.Statements.lp44HyperRules_pow (.var "x") (.var "n")))))) (.var "p"))
  result := (Toolkit.Statements.lp44HyperRules_add (Toolkit.Statements.lp44HyperRules_mul (.var "x") (Toolkit.Statements.lp44HyperRules_pow (Toolkit.Statements.lp44HyperRules_add (.var "a") (Toolkit.Statements.lp44HyperRules_mul (.var "b") (atanh (Toolkit.Statements.lp44HyperRules_mul (.var "c") (Toolkit.Statements.lp44HyperRules_pow (.var "x") (.var "n")))))) (.var "p"))) (Toolkit.Statements.lp44HyperRules_mul (.int (-1)) (Toolkit.Statements.lp44HyperRules_mul (Toolkit.Statements.lp44HyperRules_mul (Toolkit.Statements.lp44HyperRules_mul (Toolkit.Statements.lp44HyperRules_mul (.var "b") (.var "c")) (.var "n")) (.var "p")) (.var "I1"))))
  integrals := [("I1",(Toolkit.Statements.lp44HyperRules_mul (Toolkit.Statements.lp44HyperRules_mul (Toolkit.Statements.lp44HyperRules_pow (.var "x") (.var "n")) (Toolkit.Statements.lp44HyperRules_pow (Toolkit.Statements.lp44HyperRules_add (.var "a") (Toolkit.Statements.lp44HyperRules_mul (.var "b") (atanh (Toolkit.Statements.lp44HyperRules_mul (.var "c") (Toolkit.Statements.lp44HyperRules_pow (.var "x") (.var "n")))))) (Toolkit.Statements.lp44HyperRules_add (.var "p") (Toolkit.Statements.lp44HyperRules_mul (.int (-1)) (.int (1)))))) (Toolkit.Statements.lp44HyperRules_pow (Toolkit.Statements.lp44HyperRules_add (.int (1)) (Toolkit.Statements.lp44HyperRules_mul (Toolkit.Statements.lp44HyperRules_mul (.int (-1)) (Toolkit.Statements.lp44HyperRules_pow (.var "c") (.int (2)))) (Toolkit.Statements.lp44HyperRules_pow (.var "x") (Toolkit.Statements.lp44HyperRules_mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .or (.eq (.var "n") (.int (1))) (.eq (.var "p") (.int (1)))]
  priority := 6527
  description := "Rubi 7.3.1 cell 1 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp44HyperRules_revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m#1", license := some "MIT"}]}

/-- Rubi 7.3.1, release cell 2. -/
def rule2 : CRule where
  id := "integration.release4173_7_3_1_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m:2"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp44HyperRules_pow (Toolkit.Statements.lp44HyperRules_add (.var "a") (Toolkit.Statements.lp44HyperRules_mul (.var "b") (atanh (Toolkit.Statements.lp44HyperRules_pow (Toolkit.Statements.lp44HyperRules_mul (.var "c") (Toolkit.Statements.lp44HyperRules_pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))
  result := (Toolkit.Statements.lp44HyperRules_add (Toolkit.Statements.lp44HyperRules_mul (.var "x") (Toolkit.Statements.lp44HyperRules_pow (Toolkit.Statements.lp44HyperRules_add (.var "a") (Toolkit.Statements.lp44HyperRules_mul (.var "b") (atanh (Toolkit.Statements.lp44HyperRules_pow (Toolkit.Statements.lp44HyperRules_mul (.var "c") (Toolkit.Statements.lp44HyperRules_pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))) (Toolkit.Statements.lp44HyperRules_mul (.int (-1)) (Toolkit.Statements.lp44HyperRules_mul (Toolkit.Statements.lp44HyperRules_mul (Toolkit.Statements.lp44HyperRules_mul (Toolkit.Statements.lp44HyperRules_mul (.var "b") (.var "c")) (.var "n")) (.var "p")) (.var "I1"))))
  integrals := [("I1",(Toolkit.Statements.lp44HyperRules_mul (Toolkit.Statements.lp44HyperRules_mul (Toolkit.Statements.lp44HyperRules_pow (.var "x") (.var "n")) (Toolkit.Statements.lp44HyperRules_pow (Toolkit.Statements.lp44HyperRules_add (.var "a") (Toolkit.Statements.lp44HyperRules_mul (.var "b") (atanh (Toolkit.Statements.lp44HyperRules_pow (Toolkit.Statements.lp44HyperRules_mul (.var "c") (Toolkit.Statements.lp44HyperRules_pow (.var "x") (.var "n"))) (.int (-1)))))) (Toolkit.Statements.lp44HyperRules_add (.var "p") (Toolkit.Statements.lp44HyperRules_mul (.int (-1)) (.int (1)))))) (Toolkit.Statements.lp44HyperRules_pow (Toolkit.Statements.lp44HyperRules_add (.int (1)) (Toolkit.Statements.lp44HyperRules_mul (Toolkit.Statements.lp44HyperRules_mul (.int (-1)) (Toolkit.Statements.lp44HyperRules_pow (.var "c") (.int (2)))) (Toolkit.Statements.lp44HyperRules_pow (.var "x") (Toolkit.Statements.lp44HyperRules_mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .or (.eq (.var "n") (.int (1))) (.eq (.var "p") (.int (1)))]
  priority := 6528
  description := "Rubi 7.3.1 cell 2 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp44HyperRules_revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m#2", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.1 #5 -/
def rule5_power : CRule where
  id := "integration.rubi_7_3_1_pow_r5"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.var "c") (.int (-1)))) (.int (-1)))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.int 0) (.var "n")]
  priority := 14224
  description := "RUBI 7.3.1 #5"
  provenance := Toolkit.Statements.Helpers.integrationRec180_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:5" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m#5"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 7.3.1 #3 -/
def rule3 : CRule where
  id := "integration.rubi_7_3_1_r3"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:3"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.var "n")))))) (.pow (.int 2) (.int (-1))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 207267
  description := "RUBI 7.3.1 #3"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:3" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m#3"

/-- RUBI 7.3.1 #4 -/
def rule4 : CRule where
  id := "integration.rubi_7_3_1_r4"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.var "c") (.int (-1))))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "c") (.int (-1))))))) (.pow (.int 2) (.int (-1))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 207268
  description := "RUBI 7.3.1 #4"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:4" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m#4"

/-- RUBI 7.3.1 #7 -/
def rule9_old : CRule where
  id := "integration.rubi_7_3_1_old_r7"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  priority := 207273
  description := "RUBI 7.3.1 #7"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:7" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m#7"

/-- RUBI 7.3.1 #8 -/
def rule10_old : CRule where
  id := "integration.rubi_7_3_1_old_r8"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  priority := 207274
  description := "RUBI 7.3.1 #8"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:8" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m#8"

end

end OSR.Rubi.S7_3_1
