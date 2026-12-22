module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.7: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_7

section
open OSR OSR.Calculus

abbrev atanh := Expr.app1 .arctanh

abbrev tan := Expr.app1 .tan

abbrev cot := Expr.app1 .cot

abbrev sec := Expr.app1 .sec

/-- Rubi 7.3.7, release cell 44. -/
def rule44 : CRule where
  id := "integration.release4173_7_3_7_r44"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:44"
  x := "x"
  shape := .antiderivRec
  body := (atanh (Toolkit.Statements.lp41HyperRules_pow (tan (Toolkit.Statements.lp41HyperRules_add (.var "a") (Toolkit.Statements.lp41HyperRules_mul (.var "b") (.var "x")))) (.int (-1))))
  result := (Toolkit.Statements.lp41HyperRules_add (Toolkit.Statements.lp41HyperRules_mul (.var "x") (atanh (Toolkit.Statements.lp41HyperRules_pow (tan (Toolkit.Statements.lp41HyperRules_add (.var "a") (Toolkit.Statements.lp41HyperRules_mul (.var "b") (.var "x")))) (.int (-1))))) (Toolkit.Statements.lp41HyperRules_mul (.int (-1)) (Toolkit.Statements.lp41HyperRules_mul (.var "b") (.var "I1"))))
  integrals := [("I1",(Toolkit.Statements.lp41HyperRules_mul (.var "x") (sec (Toolkit.Statements.lp41HyperRules_add (Toolkit.Statements.lp41HyperRules_mul (.int (2)) (.var "a")) (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_mul (.int (2)) (.var "b")) (.var "x"))))))]
  independent := ["a", "b"]
  conditions := []
  priority := 6893
  description := "Rubi 7.3.7 cell 44 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp41HyperRules_revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#44", license := some "MIT"}]}

/-- Rubi 7.3.7, release cell 46. -/
def rule46 : CRule where
  id := "integration.release4173_7_3_7_r46"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:46"
  x := "x"
  shape := .antiderivRec
  body := (atanh (Toolkit.Statements.lp41HyperRules_pow (cot (Toolkit.Statements.lp41HyperRules_add (.var "a") (Toolkit.Statements.lp41HyperRules_mul (.var "b") (.var "x")))) (.int (-1))))
  result := (Toolkit.Statements.lp41HyperRules_add (Toolkit.Statements.lp41HyperRules_mul (.var "x") (atanh (Toolkit.Statements.lp41HyperRules_pow (cot (Toolkit.Statements.lp41HyperRules_add (.var "a") (Toolkit.Statements.lp41HyperRules_mul (.var "b") (.var "x")))) (.int (-1))))) (Toolkit.Statements.lp41HyperRules_mul (.int (-1)) (Toolkit.Statements.lp41HyperRules_mul (.var "b") (.var "I1"))))
  integrals := [("I1",(Toolkit.Statements.lp41HyperRules_mul (.var "x") (sec (Toolkit.Statements.lp41HyperRules_add (Toolkit.Statements.lp41HyperRules_mul (.int (2)) (.var "a")) (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_mul (.int (2)) (.var "b")) (.var "x"))))))]
  independent := ["a", "b"]
  conditions := []
  priority := 6895
  description := "Rubi 7.3.7 cell 46 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp41HyperRules_revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#46", license := some "MIT"}]}

/-- Rubi 7.3.7, release cell 48. -/
def rule48 : CRule where
  id := "integration.release4173_7_3_7_r48"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:48"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_pow (Toolkit.Statements.lp41HyperRules_add (.var "e") (Toolkit.Statements.lp41HyperRules_mul (.var "f") (.var "x"))) (.var "m")) (atanh (Toolkit.Statements.lp41HyperRules_pow (tan (Toolkit.Statements.lp41HyperRules_add (.var "a") (Toolkit.Statements.lp41HyperRules_mul (.var "b") (.var "x")))) (.int (-1)))))
  result := (Toolkit.Statements.lp41HyperRules_add (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_pow (Toolkit.Statements.lp41HyperRules_add (.var "e") (Toolkit.Statements.lp41HyperRules_mul (.var "f") (.var "x"))) (Toolkit.Statements.lp41HyperRules_add (.var "m") (.int (1)))) (atanh (Toolkit.Statements.lp41HyperRules_pow (tan (Toolkit.Statements.lp41HyperRules_add (.var "a") (Toolkit.Statements.lp41HyperRules_mul (.var "b") (.var "x")))) (.int (-1))))) (Toolkit.Statements.lp41HyperRules_pow (Toolkit.Statements.lp41HyperRules_mul (.var "f") (Toolkit.Statements.lp41HyperRules_add (.var "m") (.int (1)))) (.int (-1)))) (Toolkit.Statements.lp41HyperRules_mul (.int (-1)) (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_mul (.var "b") (Toolkit.Statements.lp41HyperRules_pow (Toolkit.Statements.lp41HyperRules_mul (.var "f") (Toolkit.Statements.lp41HyperRules_add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1",(Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_pow (Toolkit.Statements.lp41HyperRules_add (.var "e") (Toolkit.Statements.lp41HyperRules_mul (.var "f") (.var "x"))) (Toolkit.Statements.lp41HyperRules_add (.var "m") (.int (1)))) (sec (Toolkit.Statements.lp41HyperRules_add (Toolkit.Statements.lp41HyperRules_mul (.int (2)) (.var "a")) (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_mul (.int (2)) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 6897
  description := "Rubi 7.3.7 cell 48 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp41HyperRules_revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#48", license := some "MIT"}]}

/-- Rubi 7.3.7, release cell 50. -/
def rule50 : CRule where
  id := "integration.release4173_7_3_7_r50"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:50"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_pow (Toolkit.Statements.lp41HyperRules_add (.var "e") (Toolkit.Statements.lp41HyperRules_mul (.var "f") (.var "x"))) (.var "m")) (atanh (Toolkit.Statements.lp41HyperRules_pow (cot (Toolkit.Statements.lp41HyperRules_add (.var "a") (Toolkit.Statements.lp41HyperRules_mul (.var "b") (.var "x")))) (.int (-1)))))
  result := (Toolkit.Statements.lp41HyperRules_add (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_pow (Toolkit.Statements.lp41HyperRules_add (.var "e") (Toolkit.Statements.lp41HyperRules_mul (.var "f") (.var "x"))) (Toolkit.Statements.lp41HyperRules_add (.var "m") (.int (1)))) (atanh (Toolkit.Statements.lp41HyperRules_pow (cot (Toolkit.Statements.lp41HyperRules_add (.var "a") (Toolkit.Statements.lp41HyperRules_mul (.var "b") (.var "x")))) (.int (-1))))) (Toolkit.Statements.lp41HyperRules_pow (Toolkit.Statements.lp41HyperRules_mul (.var "f") (Toolkit.Statements.lp41HyperRules_add (.var "m") (.int (1)))) (.int (-1)))) (Toolkit.Statements.lp41HyperRules_mul (.int (-1)) (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_mul (.var "b") (Toolkit.Statements.lp41HyperRules_pow (Toolkit.Statements.lp41HyperRules_mul (.var "f") (Toolkit.Statements.lp41HyperRules_add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1",(Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_pow (Toolkit.Statements.lp41HyperRules_add (.var "e") (Toolkit.Statements.lp41HyperRules_mul (.var "f") (.var "x"))) (Toolkit.Statements.lp41HyperRules_add (.var "m") (.int (1)))) (sec (Toolkit.Statements.lp41HyperRules_add (Toolkit.Statements.lp41HyperRules_mul (.int (2)) (.var "a")) (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_mul (.int (2)) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 6899
  description := "Rubi 7.3.7 cell 50 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp41HyperRules_revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#50", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

/-- Rubi 7.3.7, release cell 4. -/
def rule4 : CRule where
  id := "integration.release4173_7_3_7_r4"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:4"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp42HyperRules_mul (Toolkit.Statements.lp42HyperRules_atanh (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_add (.var "a") (Toolkit.Statements.lp42HyperRules_mul (.var "b") (Toolkit.Statements.lp42HyperRules_pow (.var "x") (.var "n")))) (.int (-1)))) (Toolkit.Statements.lp42HyperRules_pow (.var "x") (.int (-1))))
  result := (Toolkit.Statements.lp42HyperRules_add (Toolkit.Statements.lp42HyperRules_mul (Toolkit.Statements.lp42HyperRules_mul (.int (1)) (Toolkit.Statements.lp42HyperRules_pow (.int (2)) (.int (-1)))) (.var "I1")) (Toolkit.Statements.lp42HyperRules_mul (.int (-1)) (Toolkit.Statements.lp42HyperRules_mul (Toolkit.Statements.lp42HyperRules_mul (.int (1)) (Toolkit.Statements.lp42HyperRules_pow (.int (2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(Toolkit.Statements.lp42HyperRules_mul (Toolkit.Statements.lp42HyperRules_ln (Toolkit.Statements.lp42HyperRules_add (.int (1)) (Toolkit.Statements.lp42HyperRules_mul (.int (1)) (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_add (.var "a") (Toolkit.Statements.lp42HyperRules_mul (.var "b") (Toolkit.Statements.lp42HyperRules_pow (.var "x") (.var "n")))) (.int (-1)))))) (Toolkit.Statements.lp42HyperRules_pow (.var "x") (.int (-1))))), ("I2",(Toolkit.Statements.lp42HyperRules_mul (Toolkit.Statements.lp42HyperRules_ln (Toolkit.Statements.lp42HyperRules_add (.int (1)) (Toolkit.Statements.lp42HyperRules_mul (Toolkit.Statements.lp42HyperRules_mul (.int (-1)) (.int (1))) (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_add (.var "a") (Toolkit.Statements.lp42HyperRules_mul (.var "b") (Toolkit.Statements.lp42HyperRules_pow (.var "x") (.var "n")))) (.int (-1)))))) (Toolkit.Statements.lp42HyperRules_pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := []
  priority := 6853
  description := "Rubi 7.3.7 cell 4 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp42HyperRules_revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#4", license := some "MIT"}]}

/-- Rubi 7.3.7, release cell 14. -/
def rule14 : CRule where
  id := "integration.release4173_7_3_7_r14"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:14"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp42HyperRules_atanh (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_mul (Toolkit.Statements.lp42HyperRules_mul (.var "c") (.var "x")) (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_root (Toolkit.Statements.lp42HyperRules_add (.var "a") (Toolkit.Statements.lp42HyperRules_mul (.var "b") (Toolkit.Statements.lp42HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1))))
  result := (Toolkit.Statements.lp42HyperRules_add (Toolkit.Statements.lp42HyperRules_mul (.var "x") (Toolkit.Statements.lp42HyperRules_atanh (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_mul (Toolkit.Statements.lp42HyperRules_mul (.var "c") (.var "x")) (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_root (Toolkit.Statements.lp42HyperRules_add (.var "a") (Toolkit.Statements.lp42HyperRules_mul (.var "b") (Toolkit.Statements.lp42HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1))))) (Toolkit.Statements.lp42HyperRules_mul (.int (-1)) (Toolkit.Statements.lp42HyperRules_mul (.var "c") (.var "I1"))))
  integrals := [("I1",(Toolkit.Statements.lp42HyperRules_mul (.var "x") (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_root (Toolkit.Statements.lp42HyperRules_add (.var "a") (Toolkit.Statements.lp42HyperRules_mul (.var "b") (Toolkit.Statements.lp42HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.eq (.var "b") (Toolkit.Statements.lp42HyperRules_pow (.var "c") (.int (2)))]
  priority := 6863
  description := "Rubi 7.3.7 cell 14 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp42HyperRules_revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#14", license := some "MIT"}]}

/-- Rubi 7.3.7, release cell 22. -/
def rule22 : CRule where
  id := "integration.release4173_7_3_7_r22"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:22"
  x := "x"
  shape := .antideriv
  body := (Toolkit.Statements.lp42HyperRules_mul (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_atanh (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_mul (Toolkit.Statements.lp42HyperRules_mul (.var "c") (.var "x")) (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_root (Toolkit.Statements.lp42HyperRules_add (.var "a") (Toolkit.Statements.lp42HyperRules_mul (.var "b") (Toolkit.Statements.lp42HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (.var "m")) (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_root (Toolkit.Statements.lp42HyperRules_add (.var "a") (Toolkit.Statements.lp42HyperRules_mul (.var "b") (Toolkit.Statements.lp42HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (Toolkit.Statements.lp42HyperRules_mul (Toolkit.Statements.lp42HyperRules_mul (.int (-1)) (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_atanh (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_mul (Toolkit.Statements.lp42HyperRules_mul (.var "c") (.var "x")) (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_root (Toolkit.Statements.lp42HyperRules_add (.var "a") (Toolkit.Statements.lp42HyperRules_mul (.var "b") (Toolkit.Statements.lp42HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (Toolkit.Statements.lp42HyperRules_add (.var "m") (.int (1))))) (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_mul (.var "c") (Toolkit.Statements.lp42HyperRules_add (.var "m") (.int (1)))) (.int (-1))))
  integrals := []
  independent := ["a", "b", "c", "m"]
  conditions := [.eq (.var "b") (Toolkit.Statements.lp42HyperRules_pow (.var "c") (.int (2))), .ne (.var "m") (.int (-1)),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 6871
  description := "Rubi 7.3.7 cell 22 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp42HyperRules_revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#22", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

abbrev exp := Expr.app1 .exp

abbrev tanh := Expr.app1 .tanh

abbrev coth := Expr.app1 .coth

/-- Rubi 7.3.7, release cell 2. -/
def rule2 : CRule where
  id := "integration.release4173_7_3_7_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:2"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp43HyperRules_atanh (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_add (.var "a") (Toolkit.Statements.lp43HyperRules_mul (.var "b") (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.var "n")))) (.int (-1))))
  result := (Toolkit.Statements.lp43HyperRules_add (Toolkit.Statements.lp43HyperRules_mul (.var "x") (Toolkit.Statements.lp43HyperRules_atanh (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_add (.var "a") (Toolkit.Statements.lp43HyperRules_mul (.var "b") (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.var "n")))) (.int (-1))))) (Toolkit.Statements.lp43HyperRules_mul (.int (-1)) (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (.var "b") (.var "n")) (.var "I1"))))
  integrals := [("I1",(Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.var "n")) (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_add (Toolkit.Statements.lp43HyperRules_add (Toolkit.Statements.lp43HyperRules_add (.int (1)) (Toolkit.Statements.lp43HyperRules_mul (.int (-1)) (Toolkit.Statements.lp43HyperRules_pow (.var "a") (.int (2))))) (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (.int (-1)) (.int (2))) (.var "a")) (.var "b")) (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.var "n")))) (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (.int (-1)) (Toolkit.Statements.lp43HyperRules_pow (.var "b") (.int (2)))) (Toolkit.Statements.lp43HyperRules_pow (.var "x") (Toolkit.Statements.lp43HyperRules_mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := []
  priority := 6851
  description := "Rubi 7.3.7 cell 2 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp43HyperRules_revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#2", license := some "MIT"}]}

/-- Rubi 7.3.7, release cell 20. -/
def rule20 : CRule where
  id := "integration.release4173_7_3_7_r20"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:20"
  x := "x"
  shape := .antideriv
  body := (Toolkit.Statements.lp43HyperRules_mul (.int (1)) (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_root (Toolkit.Statements.lp43HyperRules_add (.var "a") (Toolkit.Statements.lp43HyperRules_mul (.var "b") (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (Toolkit.Statements.lp43HyperRules_atanh (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (.var "c") (.var "x")) (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_root (Toolkit.Statements.lp43HyperRules_add (.var "a") (Toolkit.Statements.lp43HyperRules_mul (.var "b") (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1))))) (.int (-1))))
  result := (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (.int (-1)) (Toolkit.Statements.lp43HyperRules_pow (.var "c") (.int (-1)))) (Toolkit.Statements.lp43HyperRules_ln (Toolkit.Statements.lp43HyperRules_atanh (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (.var "c") (.var "x")) (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_root (Toolkit.Statements.lp43HyperRules_add (.var "a") (Toolkit.Statements.lp43HyperRules_mul (.var "b") (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1))))))
  integrals := []
  independent := ["a", "b", "c"]
  conditions := [.eq (.var "b") (Toolkit.Statements.lp43HyperRules_pow (.var "c") (.int (2))),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 6869
  description := "Rubi 7.3.7 cell 20 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp43HyperRules_revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#20", license := some "MIT"}]}

/-- Rubi 7.3.7, release cell 24. -/
def rule24 : CRule where
  id := "integration.release4173_7_3_7_r24"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:24"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_atanh (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (.var "c") (.var "x")) (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_root (Toolkit.Statements.lp43HyperRules_add (.var "a") (Toolkit.Statements.lp43HyperRules_mul (.var "b") (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (.var "m")) (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_root (Toolkit.Statements.lp43HyperRules_add (.var "d") (Toolkit.Statements.lp43HyperRules_mul (.var "e") (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_root (Toolkit.Statements.lp43HyperRules_add (.var "a") (Toolkit.Statements.lp43HyperRules_mul (.var "b") (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_root (Toolkit.Statements.lp43HyperRules_add (.var "d") (Toolkit.Statements.lp43HyperRules_mul (.var "e") (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1",(Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_atanh (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (.var "c") (.var "x")) (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_root (Toolkit.Statements.lp43HyperRules_add (.var "a") (Toolkit.Statements.lp43HyperRules_mul (.var "b") (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (.var "m")) (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_root (Toolkit.Statements.lp43HyperRules_add (.var "a") (Toolkit.Statements.lp43HyperRules_mul (.var "b") (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.eq (.var "b") (Toolkit.Statements.lp43HyperRules_pow (.var "c") (.int (2))), .eq (Toolkit.Statements.lp43HyperRules_add (Toolkit.Statements.lp43HyperRules_mul (.var "b") (.var "d")) (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (.int (-1)) (.var "a")) (.var "e"))) (.int (0))]
  priority := 6873
  description := "Rubi 7.3.7 cell 24 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp43HyperRules_revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#24", license := some "MIT"}]}

/-- Rubi 7.3.7, release cell 28. -/
def rule28 : CRule where
  id := "integration.release4173_7_3_7_r28"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:28"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp43HyperRules_atanh (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_add (.var "c") (Toolkit.Statements.lp43HyperRules_mul (.var "d") (tanh (Toolkit.Statements.lp43HyperRules_add (.var "a") (Toolkit.Statements.lp43HyperRules_mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (Toolkit.Statements.lp43HyperRules_add (Toolkit.Statements.lp43HyperRules_mul (.var "x") (Toolkit.Statements.lp43HyperRules_atanh (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_add (.var "c") (Toolkit.Statements.lp43HyperRules_mul (.var "d") (tanh (Toolkit.Statements.lp43HyperRules_add (.var "a") (Toolkit.Statements.lp43HyperRules_mul (.var "b") (.var "x")))))) (.int (-1))))) (Toolkit.Statements.lp43HyperRules_mul (.var "b") (.var "I1")))
  integrals := [("I1",(Toolkit.Statements.lp43HyperRules_mul (.var "x") (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_add (Toolkit.Statements.lp43HyperRules_add (.var "c") (Toolkit.Statements.lp43HyperRules_mul (.int (-1)) (.var "d"))) (Toolkit.Statements.lp43HyperRules_mul (.var "c") (exp (Toolkit.Statements.lp43HyperRules_add (Toolkit.Statements.lp43HyperRules_mul (.int (2)) (.var "a")) (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (.int (2)) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_add (.var "c") (Toolkit.Statements.lp43HyperRules_mul (.int (-1)) (.var "d"))) (.int (2))) (.int (1))]
  priority := 6877
  description := "Rubi 7.3.7 cell 28 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp43HyperRules_revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#28", license := some "MIT"}]}

/-- Rubi 7.3.7, release cell 30. -/
def rule30 : CRule where
  id := "integration.release4173_7_3_7_r30"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:30"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp43HyperRules_atanh (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_add (.var "c") (Toolkit.Statements.lp43HyperRules_mul (.var "d") (coth (Toolkit.Statements.lp43HyperRules_add (.var "a") (Toolkit.Statements.lp43HyperRules_mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (Toolkit.Statements.lp43HyperRules_add (Toolkit.Statements.lp43HyperRules_mul (.var "x") (Toolkit.Statements.lp43HyperRules_atanh (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_add (.var "c") (Toolkit.Statements.lp43HyperRules_mul (.var "d") (coth (Toolkit.Statements.lp43HyperRules_add (.var "a") (Toolkit.Statements.lp43HyperRules_mul (.var "b") (.var "x")))))) (.int (-1))))) (Toolkit.Statements.lp43HyperRules_mul (.var "b") (.var "I1")))
  integrals := [("I1",(Toolkit.Statements.lp43HyperRules_mul (.var "x") (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_add (Toolkit.Statements.lp43HyperRules_add (.var "c") (Toolkit.Statements.lp43HyperRules_mul (.int (-1)) (.var "d"))) (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (.int (-1)) (.var "c")) (exp (Toolkit.Statements.lp43HyperRules_add (Toolkit.Statements.lp43HyperRules_mul (.int (2)) (.var "a")) (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (.int (2)) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_add (.var "c") (Toolkit.Statements.lp43HyperRules_mul (.int (-1)) (.var "d"))) (.int (2))) (.int (1))]
  priority := 6879
  description := "Rubi 7.3.7 cell 30 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp43HyperRules_revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#30", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule11 : CRule where
  id := "integration.release4173_7_3_7_r11"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:11"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.pow (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app1 .arctanh (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1))))) (.int (-1)))) (.var "m"))))]
  conditions := [.ne (.var "u") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "m") (.int 0)]
  independent := ["a", "b", "c", "m", "n", "u"]
  priority := 6860
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#11", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule17 : CRule where
  id := "integration.release4173_7_3_7_r17"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:17"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int (2))), .ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d", "m"]
  priority := 6866
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#17", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule39 : CRule where
  id := "integration.release4173_7_3_7_r39"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:39"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int (1)) (.var "c")) (.var "d"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app1 .exp (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "x")))))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app1 .exp (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int (1)) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.int (1)) (.var "c")) (.var "d")) (.app1 .exp (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "x")))))) (.int (-1)))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)), .ne (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int (2))) (.int (1)),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  priority := 6888
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#39", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule40 : CRule where
  id := "integration.release4173_7_3_7_r40"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:40"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int (1)) (.var "c")) (.var "d"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app1 .exp (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "x")))))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app1 .exp (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int (1)) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.int (1)) (.var "c")) (.var "d")) (.app1 .exp (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "x")))))) (.int (-1)))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)), .ne (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int (2))) (.int (1)),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  priority := 6889
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#40", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule41 : CRule where
  id := "integration.release4173_7_3_7_r41"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:41"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int (1)) (.var "c")) (.var "d"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app1 .exp (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int (1)) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int (1)) (.var "c")) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "x")))))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app1 .exp (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "x")))))) (.int (-1)))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)), .ne (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int (2))) (.int (1)),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  priority := 6890
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#41", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule42 : CRule where
  id := "integration.release4173_7_3_7_r42"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:42"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int (1)) (.var "c")) (.var "d"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app1 .exp (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int (1)) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int (1)) (.var "c")) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "x")))))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app1 .exp (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "x")))))) (.int (-1)))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)), .ne (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int (2))) (.int (1)),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  priority := 6891
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#42", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule47 : CRule where
  id := "integration.release4173_7_3_7_r47"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:47"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app1 .arctanh (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app1 .sec (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "x"))))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "e", "f", "m"]
  priority := 6896
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#47", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rule12 : CRule where
  id := "integration.release4173_7_3_7_r12"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:12"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.pow (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.int (-1)))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app1 .arctanh (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1)))))) (.var "m"))))]
  conditions := []
  independent := ["a", "b", "c", "m", "n", "u"]
  priority := 6861
  description := "Normalize the reciprocal argument of the inverse function inside a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#12", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus Filter Topology

def rule19 : CRule where
  id := "integration.rubi_7_3_7_r19"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:19"
  shape := .antideriv; x := "x"
  body := Toolkit.Statements.Helpers.integrationAtanh_mul (.int 1) (Toolkit.Statements.Helpers.integrationAtanh_inv (Toolkit.Statements.Helpers.integrationAtanh_mul Toolkit.Statements.Helpers.integrationAtanh_rad Toolkit.Statements.Helpers.atanh))
  result := Toolkit.Statements.Helpers.integrationAtanh_mul (Toolkit.Statements.Helpers.integrationAtanh_mul (.int 1) (Toolkit.Statements.Helpers.integrationAtanh_inv (Toolkit.Statements.Helpers.integrationAtanh_v "c"))) (.app1 .ln Toolkit.Statements.Helpers.atanh)
  independent := ["a", "b", "c"]
  conditions := [.eq (Toolkit.Statements.Helpers.integrationAtanh_v "b") (Toolkit.Statements.Helpers.integrationAtanh_sq (Toolkit.Statements.Helpers.integrationAtanh_v "c")),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 73130
  description := "RUBI 7.3.7 #19: logarithm of inverse hyperbolic tangent"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:19", revision := some "be375cfd62c2ef990b0207f863123d1f83e8e929", license := some "MIT" },
    { name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#19", revision := some "61e9c18ea248061cd83c67882f7c91a73cef912d", license := some "MIT" }] }

end

section
open Calculus

/-- RUBI 7.3.7, Toolkit.Statements.Helpers.integrationBounds_source rule 35 (OSR legacy ID). -/
def rule37_source : CRule where
  id := "integration.source_7_3_7_r35"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:35"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "e") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "f") (Toolkit.Statements.Helpers.integrationBounds_v "x"))) (Toolkit.Statements.Helpers.integrationBounds_v "m")) (.app1 .arctanh (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "c") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "d")
    (.app1 .coth (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "a") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "b") (Toolkit.Statements.Helpers.integrationBounds_v "x"))))))))
  result := (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "e") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "f") (Toolkit.Statements.Helpers.integrationBounds_v "x"))) (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1))) (.app1 .arctanh (Toolkit.Statements.Helpers.integrationBounds_add
    (Toolkit.Statements.Helpers.integrationBounds_v "c") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "d") (.app1 .coth (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "a") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "b") (Toolkit.Statements.Helpers.integrationBounds_v "x")))))))) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "f") (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m")
    (Toolkit.Statements.Helpers.integrationBounds_z 1))) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "b") (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "f") (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1))) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))) (Toolkit.Statements.Helpers.integrationBounds_v
    "osrIntegral1")))
  integrals := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "e") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "f") (Toolkit.Statements.Helpers.integrationBounds_v "x"))) (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1))) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add
    (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "c") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "d"))) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "c")) (.app1 .exp (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "a")) (Toolkit.Statements.Helpers.integrationBounds_mul
    (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "b")) (Toolkit.Statements.Helpers.integrationBounds_v "x")))))) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [(Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.eq (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "c") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "d"))) (Toolkit.Statements.Helpers.integrationBounds_z
    2)) (Toolkit.Statements.Helpers.integrationBounds_z 1)),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 106734
  description := "RUBI 7.3.7, source rule 35 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationBounds_source "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:35"
    "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#35" "4.16.1"

/-- RUBI 7.3.7, Toolkit.Statements.Helpers.integrationBounds_source rule 47 (OSR legacy ID). -/
def rule49_source : CRule where
  id := "integration.source_7_3_7_r47"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:47"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "e") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "f") (Toolkit.Statements.Helpers.integrationBounds_v "x"))) (Toolkit.Statements.Helpers.integrationBounds_v "m")) (.app1 .arctanh (.app1 .cot (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "a") (Toolkit.Statements.Helpers.integrationBounds_mul
    (Toolkit.Statements.Helpers.integrationBounds_v "b") (Toolkit.Statements.Helpers.integrationBounds_v "x"))))))
  result := (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "e") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "f") (Toolkit.Statements.Helpers.integrationBounds_v "x"))) (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1))) (.app1 .arctanh
    (.app1 .cot (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "a") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "b") (Toolkit.Statements.Helpers.integrationBounds_v "x")))))) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "f") (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1))) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))) (Toolkit.Statements.Helpers.integrationBounds_mul
    (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "b")) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "f") (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1))) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))) (Toolkit.Statements.Helpers.integrationBounds_v "osrIntegral1")))
  integrals := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "e") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "f") (Toolkit.Statements.Helpers.integrationBounds_v "x"))) (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1))) (.app1
    .sec (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "a")) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "b")) (Toolkit.Statements.Helpers.integrationBounds_v "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [(Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 0)),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 106746
  description := "RUBI 7.3.7, source rule 47 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationBounds_source "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:47"
    "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#47" "4.16.1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.4 #15 -/
def rule15_miscellaneous : CRule where
  id := "integration.rubi_7_3_4_misc_r15"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app1 .ln (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 10103
  description := "RUBI 7.3.4 #15"
  provenance := Toolkit.Statements.Helpers.integrationRec126_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:15" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#15"

/-- RUBI 7.3.4 #17 -/
def rule17_miscellaneous : CRule where
  id := "integration.rubi_7_3_4_misc_r17"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 10104
  description := "RUBI 7.3.4 #17"
  provenance := Toolkit.Statements.Helpers.integrationRec126_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:17" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#17"

/-- RUBI 7.3.4 #21 -/
def rule21_miscellaneous : CRule where
  id := "integration.rubi_7_3_4_misc_r21"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:21"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "m"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "m") (.int (-1)),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 10105
  description := "RUBI 7.3.4 #21"
  provenance := Toolkit.Statements.Helpers.integrationRec126_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:21" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#21"

/-- RUBI 7.3.4 #45 -/
def rule47_miscellaneous : CRule where
  id := "integration.rubi_7_3_4_misc_r45"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sec (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 10106
  description := "RUBI 7.3.4 #45"
  provenance := Toolkit.Statements.Helpers.integrationRec126_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:45" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#45"

/-- RUBI 7.3.7 #15 -/
def rule15 : CRule where
  id := "integration.rubi_7_3_7_r15"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app1 .ln (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 10135
  description := "RUBI 7.3.7 #15"
  provenance := Toolkit.Statements.Helpers.integrationRec126_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:15" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#15"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec127_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Statements.Helpers.integrationRec127_repo, locator := legacy, revision := some Toolkit.Statements.Helpers.integrationRec127_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- RUBI 7.3.7 #17 -/
def rule17_listRule17 : CRule where
  id := "integration.rubi_7_3_7_r17"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 10201
  description := "RUBI 7.3.7 #17"
  provenance := Helpers.integrationRec127_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:17" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#17"

/-- RUBI 7.3.7 #21 -/
def rule21 : CRule where
  id := "integration.rubi_7_3_7_r21"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:21"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "m"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "m") (.int (-1)),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 10202
  description := "RUBI 7.3.7 #21"
  provenance := Helpers.integrationRec127_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:21" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#21"

/-- RUBI 7.3.7 #45 -/
def rule47_listRule45 : CRule where
  id := "integration.rubi_7_3_7_r45"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sec (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 10203
  description := "RUBI 7.3.7 #45"
  provenance := Helpers.integrationRec127_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:45" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#45"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.4 #1 -/
def rule1_miscellaneous : CRule where
  id := "integration.rubi_7_3_4_misc_r1"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:1"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "n"]
  priority := 10701
  description := "RUBI 7.3.4 #1"
  provenance := Toolkit.Statements.Helpers.integrationRec131_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:1" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#1"

/-- RUBI 7.3.7 #1 -/
def rule1 : CRule where
  id := "integration.rubi_7_3_7_r1"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:1"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "n"]
  priority := 10702
  description := "RUBI 7.3.7 #1"
  provenance := Toolkit.Statements.Helpers.integrationRec131_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:1" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.4 #13 -/
def rule13_miscellaneous : CRule where
  id := "integration.rubi_7_3_4_misc_r13"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:13"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2))]
  priority := 11101
  description := "RUBI 7.3.4 #13"
  provenance := Toolkit.Statements.Helpers.integrationRec135_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:13" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#13"

/-- RUBI 7.3.7 #13 -/
def rule13 : CRule where
  id := "integration.rubi_7_3_7_r13"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:13"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2))]
  priority := 11102
  description := "RUBI 7.3.7 #13"
  provenance := Toolkit.Statements.Helpers.integrationRec135_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:13" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#13"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.7 #3 -/
def rule3 : CRule where
  id := "integration.rubi_7_3_7_r3"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.var "a")) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "a"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n"))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "n"]
  priority := 11505
  description := "RUBI 7.3.7 #3"
  provenance := Toolkit.Statements.Helpers.integrationRec139_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:3" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#3"

/-- RUBI 7.3.4 #3 -/
def rule3_miscellaneous : CRule where
  id := "integration.rubi_7_3_4_misc_r3"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.var "a")) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "a"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n"))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "n"]
  priority := 11506
  description := "RUBI 7.3.4 #3"
  provenance := Toolkit.Statements.Helpers.integrationRec139_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:3" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#3"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec149_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Statements.Helpers.integrationRec149_repo, locator := legacy, revision := some Toolkit.Statements.Helpers.integrationRec149_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- RUBI 7.3.4 #7 -/
def rule7_miscellaneous : CRule where
  id := "integration.rubi_7_3_4_misc_r7"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:7"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.var "a")) (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))),
    ("I2", (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "a"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "f"]
  priority := 11831
  description := "RUBI 7.3.4 #7"
  provenance := Helpers.integrationRec149_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:7" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#7"

/-- RUBI 7.3.4 #9 -/
def rule9_miscellaneous : CRule where
  id := "integration.rubi_7_3_4_misc_r9"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.var "a")) (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "a"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))))]
  independent := ["a", "b", "c", "d", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0)]
  priority := 11832
  description := "RUBI 7.3.4 #9"
  provenance := Helpers.integrationRec149_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:9" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#9"

/-- RUBI 7.3.7 #7 -/
def rule7 : CRule where
  id := "integration.rubi_7_3_7_r7"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:7"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.var "a")) (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))),
    ("I2", (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "a"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "f"]
  priority := 11833
  description := "RUBI 7.3.7 #7"
  provenance := Helpers.integrationRec149_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:7" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#7"

/-- RUBI 7.3.7 #9 -/
def rule9 : CRule where
  id := "integration.rubi_7_3_7_r9"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.var "a")) (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "a"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))))]
  independent := ["a", "b", "c", "d", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0)]
  priority := 11834
  description := "RUBI 7.3.7 #9"
  provenance := Helpers.integrationRec149_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:9" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#9"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.4 #23 -/
def rule23_miscellaneous : CRule where
  id := "integration.rubi_7_3_4_misc_r23"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0)]
  priority := 11836
  description := "RUBI 7.3.4 #23"
  provenance := Toolkit.Statements.Helpers.integrationRec150_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:23" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#23"

/-- RUBI 7.3.7 #23 -/
def rule23 : CRule where
  id := "integration.rubi_7_3_7_r23"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0)]
  priority := 11837
  description := "RUBI 7.3.7 #23"
  provenance := Toolkit.Statements.Helpers.integrationRec150_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:23" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#23"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.4 #41 -/
def rule43_miscellaneous : CRule where
  id := "integration.rubi_7_3_4_misc_r41"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:41"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.app1 .sec (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b"]
  priority := 11874
  description := "RUBI 7.3.4 #41"
  provenance := Toolkit.Statements.Helpers.integrationRec158_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:41" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#41"

/-- RUBI 7.3.7 #41 -/
def rule43 : CRule where
  id := "integration.rubi_7_3_7_r41"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:41"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.app1 .sec (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b"]
  priority := 11875
  description := "RUBI 7.3.7 #41"
  provenance := Toolkit.Statements.Helpers.integrationRec158_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:41" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#41"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.7 #37 -/
def rule39_listRule37 : CRule where
  id := "integration.rubi_7_3_7_r37"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 12011
  description := "RUBI 7.3.7 #37"
  provenance := Toolkit.Statements.Helpers.integrationRec168_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:37" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#37"

/-- RUBI 7.3.4 #33 -/
def rule35_miscellaneous : CRule where
  id := "integration.rubi_7_3_4_misc_r33"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.var "c") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 12012
  description := "RUBI 7.3.4 #33"
  provenance := Toolkit.Statements.Helpers.integrationRec168_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:33" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#33"

/-- RUBI 7.3.7 #39 -/
def rule41_listRule39 : CRule where
  id := "integration.rubi_7_3_7_r39"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 12015
  description := "RUBI 7.3.7 #39"
  provenance := Toolkit.Statements.Helpers.integrationRec168_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:39" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#39"

/-- RUBI 7.3.4 #37 -/
def rule39_miscellaneous : CRule where
  id := "integration.rubi_7_3_4_misc_r37"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 12018
  description := "RUBI 7.3.4 #37"
  provenance := Toolkit.Statements.Helpers.integrationRec168_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:37" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#37"

/-- RUBI 7.3.4 #39 -/
def rule41_miscellaneous : CRule where
  id := "integration.rubi_7_3_4_misc_r39"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 12022
  description := "RUBI 7.3.4 #39"
  provenance := Toolkit.Statements.Helpers.integrationRec168_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:39" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#39"

/-- RUBI 7.3.7 #33 -/
def rule35 : CRule where
  id := "integration.rubi_7_3_7_r33"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.var "c") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 12027
  description := "RUBI 7.3.7 #33"
  provenance := Toolkit.Statements.Helpers.integrationRec168_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:33" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#33"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.7 #40 -/
def rule42_listRule40 : CRule where
  id := "integration.rubi_7_3_7_r40"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 14018
  description := "RUBI 7.3.7 #40"
  provenance := Toolkit.Statements.Helpers.integrationRec179_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:40" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#40"

/-- RUBI 7.3.4 #40 -/
def rule42_miscellaneous : CRule where
  id := "integration.rubi_7_3_4_misc_r40"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 14020
  description := "RUBI 7.3.4 #40"
  provenance := Toolkit.Statements.Helpers.integrationRec179_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:40" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#40"

/-- RUBI 7.3.7 #38 -/
def rule40_listRule38 : CRule where
  id := "integration.rubi_7_3_7_r38"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 14033
  description := "RUBI 7.3.7 #38"
  provenance := Toolkit.Statements.Helpers.integrationRec179_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:38" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#38"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.4 #38 -/
def rule40_miscellaneous : CRule where
  id := "integration.rubi_7_3_4_misc_r38"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 14201
  description := "RUBI 7.3.4 #38"
  provenance := Toolkit.Statements.Helpers.integrationRec180_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:38" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#38"

/-- RUBI 7.3.7 #34 -/
def rule36 : CRule where
  id := "integration.rubi_7_3_7_r34"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.var "c") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 14213
  description := "RUBI 7.3.7 #34"
  provenance := Toolkit.Statements.Helpers.integrationRec180_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:34" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#34"

/-- RUBI 7.3.4 #34 -/
def rule36_miscellaneous : CRule where
  id := "integration.rubi_7_3_4_misc_r34"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.var "c") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 14214
  description := "RUBI 7.3.4 #34"
  provenance := Toolkit.Statements.Helpers.integrationRec180_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:34" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#34"

end

section
open Calculus

/-- RUBI 7.3.7, Toolkit.Statements.Helpers.integrationRecovered_source rule 25 (OSR legacy ID). -/
def rule27_source : CRule where
  id := "integration.source_7_3_7_r25"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:25"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .arctanh (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "d") (.app1 .tanh (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))))
  result := (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "x") (.app1 .arctanh (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "d") (.app1 .tanh (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b")
    (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_v "osrIntegral1")))
  integrals := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "x") (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "d"))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "c")
    (.app1 .exp (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "a")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "b")) (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))) (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [(.eq (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "d"))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_z 1))]
  priority := 106724
  description := "RUBI 7.3.7, source rule 25 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:25"
    "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#25" "4.16.1"

/-- RUBI 7.3.7, Toolkit.Statements.Helpers.integrationRecovered_source rule 27 (OSR legacy ID). -/
def rule29_source : CRule where
  id := "integration.source_7_3_7_r27"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:27"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .arctanh (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "d") (.app1 .coth (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))))
  result := (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "x") (.app1 .arctanh (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "d") (.app1 .coth (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b")
    (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_v "osrIntegral1")))
  integrals := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "x") (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "d"))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z
    (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "c")) (.app1 .exp (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "a")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "b")) (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))) (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [(.eq (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "d"))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_z 1))]
  priority := 106726
  description := "RUBI 7.3.7, source rule 27 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:27"
    "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#27" "4.16.1"

/-- RUBI 7.3.7, Toolkit.Statements.Helpers.integrationRecovered_source rule 29 (OSR legacy ID). -/
def rule31_source : CRule where
  id := "integration.source_7_3_7_r29"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:29"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .arctanh (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "d") (.app1 .tanh (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))))
  result := (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "x") (.app1 .arctanh (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "d") (.app1 .tanh (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v
    "b") (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_z 1) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "c"))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "d")))) (Toolkit.Statements.Helpers.integrationRecovered_v
    "osrIntegral1"))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "b")) (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_z 1) (Toolkit.Statements.Helpers.integrationRecovered_v "c")) (Toolkit.Statements.Helpers.integrationRecovered_v "d"))) (Toolkit.Statements.Helpers.integrationRecovered_v "osrIntegral2")))
  integrals := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "x") (.app1 .exp (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "a")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v
    "b")) (Toolkit.Statements.Helpers.integrationRecovered_v "x"))))) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_z 1) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "c"))) (Toolkit.Statements.Helpers.integrationRecovered_v "d")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_z 1) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z
    (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "c"))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "d"))) (.app1 .exp (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "a")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "b")) (Toolkit.Statements.Helpers.integrationRecovered_v
    "x")))))) (Toolkit.Statements.Helpers.integrationRecovered_z (-1))))), ("osrIntegral2", (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "x") (.app1 .exp (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "a")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul
    (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "b")) (Toolkit.Statements.Helpers.integrationRecovered_v "x"))))) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_z 1) (Toolkit.Statements.Helpers.integrationRecovered_v "c")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "d"))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_z 1)
    (Toolkit.Statements.Helpers.integrationRecovered_v "c")) (Toolkit.Statements.Helpers.integrationRecovered_v "d")) (.app1 .exp (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "a")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "b")) (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))) (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [(.ne (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "d"))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_z 1))]
  priority := 106728
  description := "RUBI 7.3.7, source rule 29 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:29"
    "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#29" "4.16.1"

/-- RUBI 7.3.7, Toolkit.Statements.Helpers.integrationRecovered_source rule 31 (OSR legacy ID). -/
def rule33_source : CRule where
  id := "integration.source_7_3_7_r31"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:31"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .arctanh (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "d") (.app1 .coth (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))))
  result := (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "x") (.app1 .arctanh (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "d") (.app1 .coth (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v
    "b") (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_z 1) (Toolkit.Statements.Helpers.integrationRecovered_v "c")) (Toolkit.Statements.Helpers.integrationRecovered_v "d"))) (Toolkit.Statements.Helpers.integrationRecovered_v "osrIntegral1"))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul
    (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "b")) (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_z 1) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "c"))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "d")))) (Toolkit.Statements.Helpers.integrationRecovered_v
    "osrIntegral2")))
  integrals := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "x") (.app1 .exp (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "a")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v
    "b")) (Toolkit.Statements.Helpers.integrationRecovered_v "x"))))) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_z 1) (Toolkit.Statements.Helpers.integrationRecovered_v "c")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "d"))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add
    (Toolkit.Statements.Helpers.integrationRecovered_z 1) (Toolkit.Statements.Helpers.integrationRecovered_v "c")) (Toolkit.Statements.Helpers.integrationRecovered_v "d"))) (.app1 .exp (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "a")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "b")) (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))) (Toolkit.Statements.Helpers.integrationRecovered_z
    (-1))))), ("osrIntegral2", (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "x") (.app1 .exp (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "a")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "b"))
    (Toolkit.Statements.Helpers.integrationRecovered_v "x"))))) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_z 1) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "c"))) (Toolkit.Statements.Helpers.integrationRecovered_v "d")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_z 1)
    (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "c"))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "d")))) (.app1 .exp (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "a")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v
    "b")) (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))) (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [(.ne (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "d"))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_z 1))]
  priority := 106730
  description := "RUBI 7.3.7, source rule 31 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:31"
    "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#31" "4.16.1"

/-- RUBI 7.3.7, Toolkit.Statements.Helpers.integrationRecovered_source rule 43 (OSR legacy ID). -/
def rule45_source : CRule where
  id := "integration.source_7_3_7_r43"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:43"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .arctanh (.app1 .cot (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))
  result := (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "x") (.app1 .arctanh (.app1 .cot (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z
    (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "b")) (Toolkit.Statements.Helpers.integrationRecovered_v "osrIntegral1")))
  integrals := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "x") (.app1 .sec (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "a")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "b")) (Toolkit.Statements.Helpers.integrationRecovered_v
    "x"))))))]
  independent := ["a", "b"]
  priority := 106742
  description := "RUBI 7.3.7, source rule 43 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:43"
    "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#43" "4.16.1"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 7.3.4 #5 -/
def rule5_miscellaneous : CRule where
  id := "integration.rubi_7_3_4_misc_r5"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["m", "a", "b", "n"]
  conditions := [.rat (.var "m"),
    .rat (.var "n"),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .add (.var "m") (.int 1)) (.var "n")]
  priority := 207629
  description := "RUBI 7.3.4 #5"
  provenance := _root_.OSR.IntegrationNum1.Helpers.migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:5" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#5"

/-- RUBI 7.3.4 #6 -/
def rule6 : CRule where
  id := "integration.rubi_7_3_4_r6"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .arctanh (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["m", "a", "b", "n"]
  conditions := [.rat (.var "m"),
    .rat (.var "n"),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .add (.var "m") (.int 1)) (.var "n")]
  priority := 207630
  description := "RUBI 7.3.4 #6"
  provenance := _root_.OSR.IntegrationNum1.Helpers.migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:6" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#6"

/-- RUBI 7.3.4 #8 -/
def rule8 : CRule where
  id := "integration.rubi_7_3_4_r8"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:8"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))))),
    ("I2", (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))))]
  independent := ["a", "b", "f", "c", "d"]
  priority := 207632
  description := "RUBI 7.3.4 #8"
  provenance := _root_.OSR.IntegrationNum1.Helpers.migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:8" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#8"

/-- RUBI 7.3.4 #10 -/
def rule10 : CRule where
  id := "integration.rubi_7_3_4_r10"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .arctanh (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))))))]
  independent := ["m", "a", "b", "f", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0)]
  priority := 207634
  description := "RUBI 7.3.4 #10"
  provenance := _root_.OSR.IntegrationNum1.Helpers.migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:10" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#10"

/-- RUBI 7.3.4 #16 -/
def rule16_miscellaneous : CRule where
  id := "integration.rubi_7_3_4_misc_r16"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctanh (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app1 .arctanh (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))) (.app1 .ln (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207640
  description := "RUBI 7.3.4 #16"
  provenance := _root_.OSR.IntegrationNum1.Helpers.migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:16" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#16"

/-- RUBI 7.3.4 #18 -/
def rule18 : CRule where
  id := "integration.rubi_7_3_4_r18"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app1 .arctanh (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["d", "m", "c", "a", "b"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "m") (.int (-1))]
  priority := 207642
  description := "RUBI 7.3.4 #18"
  provenance := _root_.OSR.IntegrationNum1.Helpers.migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:18" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#18"

/-- RUBI 7.3.4 #30 -/
def rule32 : CRule where
  id := "integration.rubi_7_3_4_r30"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:30"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d"))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int 1)]
  priority := 207656
  description := "RUBI 7.3.4 #30"
  provenance := _root_.OSR.IntegrationNum1.Helpers.migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:30" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#30"

/-- RUBI 7.3.4 #32 -/
def rule34 : CRule where
  id := "integration.rubi_7_3_4_r32"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:32"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d"))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207658
  description := "RUBI 7.3.4 #32"
  provenance := _root_.OSR.IntegrationNum1.Helpers.migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:32" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#32"

/-- RUBI 7.3.4 #36 -/
def rule38 : CRule where
  id := "integration.rubi_7_3_4_r36"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207662
  description := "RUBI 7.3.4 #36"
  provenance := _root_.OSR.IntegrationNum1.Helpers.migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:36" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#36"

end

end OSR.Rubi.S7_3_7
