module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_3_7

section
open OSR OSR.Calculus

abbrev lp41HyperRules_atan := Expr.app1 .arctan

abbrev sech := Expr.app1 .sech

abbrev tanh := Expr.app1 .tanh

abbrev coth := Expr.app1 .coth

/-- Rubi 5.3.7, release cell 46. -/
def rule46 : CRule where
  id := "integration.release4173_5_3_7_r46"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:46"
  x := "x"
  shape := .antiderivRec
  body := (lp41HyperRules_atan (Toolkit.Statements.lp41HyperRules_pow (tanh (Toolkit.Statements.lp41HyperRules_add (.var "a") (Toolkit.Statements.lp41HyperRules_mul (.var "b") (.var "x")))) (.int (-1))))
  result := (Toolkit.Statements.lp41HyperRules_add (Toolkit.Statements.lp41HyperRules_mul (.var "x") (lp41HyperRules_atan (Toolkit.Statements.lp41HyperRules_pow (tanh (Toolkit.Statements.lp41HyperRules_add (.var "a") (Toolkit.Statements.lp41HyperRules_mul (.var "b") (.var "x")))) (.int (-1))))) (Toolkit.Statements.lp41HyperRules_mul (.var "b") (.var "I1")))
  integrals := [("I1",(Toolkit.Statements.lp41HyperRules_mul (.var "x") (sech (Toolkit.Statements.lp41HyperRules_add (Toolkit.Statements.lp41HyperRules_mul (.int (2)) (.var "a")) (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_mul (.int (2)) (.var "b")) (.var "x"))))))]
  independent := ["a", "b"]
  conditions := []
  priority := 5794
  description := "Rubi 5.3.7 cell 46 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp41HyperRules_revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#46", license := some "MIT"}]}

/-- Rubi 5.3.7, release cell 48. -/
def rule48 : CRule where
  id := "integration.release4173_5_3_7_r48"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:48"
  x := "x"
  shape := .antiderivRec
  body := (lp41HyperRules_atan (Toolkit.Statements.lp41HyperRules_pow (coth (Toolkit.Statements.lp41HyperRules_add (.var "a") (Toolkit.Statements.lp41HyperRules_mul (.var "b") (.var "x")))) (.int (-1))))
  result := (Toolkit.Statements.lp41HyperRules_add (Toolkit.Statements.lp41HyperRules_mul (.var "x") (lp41HyperRules_atan (Toolkit.Statements.lp41HyperRules_pow (coth (Toolkit.Statements.lp41HyperRules_add (.var "a") (Toolkit.Statements.lp41HyperRules_mul (.var "b") (.var "x")))) (.int (-1))))) (Toolkit.Statements.lp41HyperRules_mul (.int (-1)) (Toolkit.Statements.lp41HyperRules_mul (.var "b") (.var "I1"))))
  integrals := [("I1",(Toolkit.Statements.lp41HyperRules_mul (.var "x") (sech (Toolkit.Statements.lp41HyperRules_add (Toolkit.Statements.lp41HyperRules_mul (.int (2)) (.var "a")) (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_mul (.int (2)) (.var "b")) (.var "x"))))))]
  independent := ["a", "b"]
  conditions := []
  priority := 5796
  description := "Rubi 5.3.7 cell 48 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp41HyperRules_revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#48", license := some "MIT"}]}

/-- Rubi 5.3.7, release cell 50. -/
def rule50 : CRule where
  id := "integration.release4173_5_3_7_r50"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:50"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_pow (Toolkit.Statements.lp41HyperRules_add (.var "e") (Toolkit.Statements.lp41HyperRules_mul (.var "f") (.var "x"))) (.var "m")) (lp41HyperRules_atan (Toolkit.Statements.lp41HyperRules_pow (tanh (Toolkit.Statements.lp41HyperRules_add (.var "a") (Toolkit.Statements.lp41HyperRules_mul (.var "b") (.var "x")))) (.int (-1)))))
  result := (Toolkit.Statements.lp41HyperRules_add (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_pow (Toolkit.Statements.lp41HyperRules_add (.var "e") (Toolkit.Statements.lp41HyperRules_mul (.var "f") (.var "x"))) (Toolkit.Statements.lp41HyperRules_add (.var "m") (.int (1)))) (lp41HyperRules_atan (Toolkit.Statements.lp41HyperRules_pow (tanh (Toolkit.Statements.lp41HyperRules_add (.var "a") (Toolkit.Statements.lp41HyperRules_mul (.var "b") (.var "x")))) (.int (-1))))) (Toolkit.Statements.lp41HyperRules_pow (Toolkit.Statements.lp41HyperRules_mul (.var "f") (Toolkit.Statements.lp41HyperRules_add (.var "m") (.int (1)))) (.int (-1)))) (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_mul (.var "b") (Toolkit.Statements.lp41HyperRules_pow (Toolkit.Statements.lp41HyperRules_mul (.var "f") (Toolkit.Statements.lp41HyperRules_add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1",(Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_pow (Toolkit.Statements.lp41HyperRules_add (.var "e") (Toolkit.Statements.lp41HyperRules_mul (.var "f") (.var "x"))) (Toolkit.Statements.lp41HyperRules_add (.var "m") (.int (1)))) (sech (Toolkit.Statements.lp41HyperRules_add (Toolkit.Statements.lp41HyperRules_mul (.int (2)) (.var "a")) (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_mul (.int (2)) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 5798
  description := "Rubi 5.3.7 cell 50 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp41HyperRules_revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#50", license := some "MIT"}]}

/-- Rubi 5.3.7, release cell 52. -/
def rule52 : CRule where
  id := "integration.release4173_5_3_7_r52"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:52"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_pow (Toolkit.Statements.lp41HyperRules_add (.var "e") (Toolkit.Statements.lp41HyperRules_mul (.var "f") (.var "x"))) (.var "m")) (lp41HyperRules_atan (Toolkit.Statements.lp41HyperRules_pow (coth (Toolkit.Statements.lp41HyperRules_add (.var "a") (Toolkit.Statements.lp41HyperRules_mul (.var "b") (.var "x")))) (.int (-1)))))
  result := (Toolkit.Statements.lp41HyperRules_add (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_pow (Toolkit.Statements.lp41HyperRules_add (.var "e") (Toolkit.Statements.lp41HyperRules_mul (.var "f") (.var "x"))) (Toolkit.Statements.lp41HyperRules_add (.var "m") (.int (1)))) (lp41HyperRules_atan (Toolkit.Statements.lp41HyperRules_pow (coth (Toolkit.Statements.lp41HyperRules_add (.var "a") (Toolkit.Statements.lp41HyperRules_mul (.var "b") (.var "x")))) (.int (-1))))) (Toolkit.Statements.lp41HyperRules_pow (Toolkit.Statements.lp41HyperRules_mul (.var "f") (Toolkit.Statements.lp41HyperRules_add (.var "m") (.int (1)))) (.int (-1)))) (Toolkit.Statements.lp41HyperRules_mul (.int (-1)) (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_mul (.var "b") (Toolkit.Statements.lp41HyperRules_pow (Toolkit.Statements.lp41HyperRules_mul (.var "f") (Toolkit.Statements.lp41HyperRules_add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1",(Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_pow (Toolkit.Statements.lp41HyperRules_add (.var "e") (Toolkit.Statements.lp41HyperRules_mul (.var "f") (.var "x"))) (Toolkit.Statements.lp41HyperRules_add (.var "m") (.int (1)))) (sech (Toolkit.Statements.lp41HyperRules_add (Toolkit.Statements.lp41HyperRules_mul (.int (2)) (.var "a")) (Toolkit.Statements.lp41HyperRules_mul (Toolkit.Statements.lp41HyperRules_mul (.int (2)) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 5800
  description := "Rubi 5.3.7 cell 52 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp41HyperRules_revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#52", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

/-- Rubi 5.3.7, release cell 14. -/
def rule14 : CRule where
  id := "integration.release4173_5_3_7_r14"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:14"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp42HyperRules_atan (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_mul (Toolkit.Statements.lp42HyperRules_mul (.var "c") (.var "x")) (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_root (Toolkit.Statements.lp42HyperRules_add (.var "a") (Toolkit.Statements.lp42HyperRules_mul (.var "b") (Toolkit.Statements.lp42HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1))))
  result := (Toolkit.Statements.lp42HyperRules_add (Toolkit.Statements.lp42HyperRules_mul (.var "x") (Toolkit.Statements.lp42HyperRules_atan (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_mul (Toolkit.Statements.lp42HyperRules_mul (.var "c") (.var "x")) (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_root (Toolkit.Statements.lp42HyperRules_add (.var "a") (Toolkit.Statements.lp42HyperRules_mul (.var "b") (Toolkit.Statements.lp42HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1))))) (Toolkit.Statements.lp42HyperRules_mul (.var "c") (.var "I1")))
  integrals := [("I1",(Toolkit.Statements.lp42HyperRules_mul (.var "x") (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_root (Toolkit.Statements.lp42HyperRules_add (.var "a") (Toolkit.Statements.lp42HyperRules_mul (.var "b") (Toolkit.Statements.lp42HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.eq (Toolkit.Statements.lp42HyperRules_add (.var "b") (Toolkit.Statements.lp42HyperRules_pow (.var "c") (.int (2)))) (.int (0))]
  priority := 5762
  description := "Rubi 5.3.7 cell 14 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp42HyperRules_revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#14", license := some "MIT"}]}

/-- Rubi 5.3.7, release cell 22. -/
def rule22 : CRule where
  id := "integration.release4173_5_3_7_r22"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:22"
  x := "x"
  shape := .antideriv
  body := (Toolkit.Statements.lp42HyperRules_mul (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_atan (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_mul (Toolkit.Statements.lp42HyperRules_mul (.var "c") (.var "x")) (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_root (Toolkit.Statements.lp42HyperRules_add (.var "a") (Toolkit.Statements.lp42HyperRules_mul (.var "b") (Toolkit.Statements.lp42HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (.var "m")) (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_root (Toolkit.Statements.lp42HyperRules_add (.var "a") (Toolkit.Statements.lp42HyperRules_mul (.var "b") (Toolkit.Statements.lp42HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (Toolkit.Statements.lp42HyperRules_mul (Toolkit.Statements.lp42HyperRules_mul (.int (-1)) (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_atan (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_mul (Toolkit.Statements.lp42HyperRules_mul (.var "c") (.var "x")) (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_root (Toolkit.Statements.lp42HyperRules_add (.var "a") (Toolkit.Statements.lp42HyperRules_mul (.var "b") (Toolkit.Statements.lp42HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (Toolkit.Statements.lp42HyperRules_add (.var "m") (.int (1))))) (Toolkit.Statements.lp42HyperRules_pow (Toolkit.Statements.lp42HyperRules_mul (.var "c") (Toolkit.Statements.lp42HyperRules_add (.var "m") (.int (1)))) (.int (-1))))
  integrals := []
  independent := ["a", "b", "c", "m"]
  conditions := [.eq (Toolkit.Statements.lp42HyperRules_add (.var "b") (Toolkit.Statements.lp42HyperRules_pow (.var "c") (.int (2)))) (.int (0)), .ne (.var "m") (.int (-1))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))) (.int 2)))]
  priority := 5770
  description := "Rubi 5.3.7 cell 22 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp42HyperRules_revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#22", license := some "MIT"}]}

/-- The heads `rule22` uses, with their registered meanings. -/
noncomputable def rule22.heads : List OSR.HeadSem := []

end

section
open OSR OSR.Calculus

abbrev lp43HyperRules_atan := Expr.app1 .arctan

/-- Rubi 5.3.7, release cell 2. -/
def rule2 : CRule where
  id := "integration.release4173_5_3_7_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:2"
  x := "x"
  shape := .antiderivRec
  body := (lp43HyperRules_atan (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_add (.var "a") (Toolkit.Statements.lp43HyperRules_mul (.var "b") (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.var "n")))) (.int (-1))))
  result := (Toolkit.Statements.lp43HyperRules_add (Toolkit.Statements.lp43HyperRules_mul (.var "x") (lp43HyperRules_atan (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_add (.var "a") (Toolkit.Statements.lp43HyperRules_mul (.var "b") (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.var "n")))) (.int (-1))))) (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (.var "b") (.var "n")) (.var "I1")))
  integrals := [("I1",(Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.var "n")) (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_add (Toolkit.Statements.lp43HyperRules_add (Toolkit.Statements.lp43HyperRules_add (.int (1)) (Toolkit.Statements.lp43HyperRules_pow (.var "a") (.int (2)))) (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (.int (2)) (.var "a")) (.var "b")) (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.var "n")))) (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_pow (.var "b") (.int (2))) (Toolkit.Statements.lp43HyperRules_pow (.var "x") (Toolkit.Statements.lp43HyperRules_mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := []
  priority := 5750
  description := "Rubi 5.3.7 cell 2 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp43HyperRules_revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#2", license := some "MIT"}]}

/-- Rubi 5.3.7, release cell 24. -/
def rule24 : CRule where
  id := "integration.release4173_5_3_7_r24"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:24"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_pow (lp43HyperRules_atan (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (.var "c") (.var "x")) (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_root (Toolkit.Statements.lp43HyperRules_add (.var "a") (Toolkit.Statements.lp43HyperRules_mul (.var "b") (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (.var "m")) (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_root (Toolkit.Statements.lp43HyperRules_add (.var "d") (Toolkit.Statements.lp43HyperRules_mul (.var "e") (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_root (Toolkit.Statements.lp43HyperRules_add (.var "a") (Toolkit.Statements.lp43HyperRules_mul (.var "b") (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_root (Toolkit.Statements.lp43HyperRules_add (.var "d") (Toolkit.Statements.lp43HyperRules_mul (.var "e") (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1",(Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_pow (lp43HyperRules_atan (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (.var "c") (.var "x")) (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_root (Toolkit.Statements.lp43HyperRules_add (.var "a") (Toolkit.Statements.lp43HyperRules_mul (.var "b") (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (.var "m")) (Toolkit.Statements.lp43HyperRules_pow (Toolkit.Statements.lp43HyperRules_root (Toolkit.Statements.lp43HyperRules_add (.var "a") (Toolkit.Statements.lp43HyperRules_mul (.var "b") (Toolkit.Statements.lp43HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.eq (Toolkit.Statements.lp43HyperRules_add (.var "b") (Toolkit.Statements.lp43HyperRules_pow (.var "c") (.int (2)))) (.int (0)), .eq (Toolkit.Statements.lp43HyperRules_add (Toolkit.Statements.lp43HyperRules_mul (.var "b") (.var "d")) (Toolkit.Statements.lp43HyperRules_mul (Toolkit.Statements.lp43HyperRules_mul (.int (-1)) (.var "a")) (.var "e"))) (.int (0))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))) (.int 2)))]
  priority := 5772
  description := "Rubi 5.3.7 cell 24 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp43HyperRules_revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#24", license := some "MIT"}]}

/-- The heads `rule24` uses, with their registered meanings. -/
noncomputable def rule24.heads : List OSR.HeadSem := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule11 : CRule where
  id := "integration.release4173_5_3_7_r11"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:11"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.pow (.app1 .arctan (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app1 .arctan (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1))))) (.int (-1)))) (.var "m"))))]
  conditions := [.ne (.var "u") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "m") (.int 0)]
  independent := ["a", "b", "c", "m", "n", "u"]
  priority := 5759
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#11", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule17 : CRule where
  id := "integration.release4173_5_3_7_r17"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:17"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int (2)))) (.int (0)), .ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d", "m"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int 2)))]
  priority := 5765
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#17", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rule17` uses, with their registered meanings. -/
noncomputable def rule17.heads : List OSR.HeadSem := []

def rule49 : CRule where
  id := "integration.release4173_5_3_7_r49"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:49"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app1 .arctan (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app1 .sech (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "x"))))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "e", "f", "m"]
  priority := 5797
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#49", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rule12 : CRule where
  id := "integration.release4173_5_3_7_r12"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:12"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.pow (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.int (-1)))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app1 .arctan (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1)))))) (.var "m"))))]
  conditions := []
  independent := ["a", "b", "c", "m", "n", "u"]
  priority := 5760
  description := "Normalize the reciprocal argument of the inverse function inside a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#12", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open Calculus

/-- RUBI 5.3.7, Toolkit.Statements.Helpers.integrationBounds_source rule 59 (OSR legacy ID). -/
def rule61_source : CRule where
  id := "integration.source_5_3_7_r59"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:59"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "e") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "f") (Toolkit.Statements.Helpers.integrationBounds_v "x"))) (Toolkit.Statements.Helpers.integrationBounds_v "m")) (.app1 .arctan (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "c") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "d")
    (.app1 .tanh (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "a") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "b") (Toolkit.Statements.Helpers.integrationBounds_v "x"))))))))
  result := (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "e") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "f") (Toolkit.Statements.Helpers.integrationBounds_v "x"))) (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1))) (.app1 .arctan (Toolkit.Statements.Helpers.integrationBounds_add
    (Toolkit.Statements.Helpers.integrationBounds_v "c") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "d") (.app1 .tanh (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "a") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "b") (Toolkit.Statements.Helpers.integrationBounds_v "x")))))))) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "f") (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m")
    (Toolkit.Statements.Helpers.integrationBounds_z 1))) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "b")) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "f") (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1))) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))) (Toolkit.Statements.Helpers.integrationBounds_v
    "osrIntegral1")))
  integrals := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "e") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "f") (Toolkit.Statements.Helpers.integrationBounds_v "x"))) (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1))) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add
    (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "c") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "d"))) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "c") (.app1 .exp (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "a")) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v
    "b")) (Toolkit.Statements.Helpers.integrationBounds_v "x")))))) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [(Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.eq (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "c") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "d"))) (Toolkit.Statements.Helpers.integrationBounds_z
    2)) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))]
  priority := 105667
  description := "RUBI 5.3.7, source rule 59 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationBounds_source "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:59"
    "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#59" "4.16.1"

/-- RUBI 5.3.7, Toolkit.Statements.Helpers.integrationBounds_source rule 61 (OSR legacy ID). -/
def rule63_source : CRule where
  id := "integration.source_5_3_7_r61"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:61"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "e") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "f") (Toolkit.Statements.Helpers.integrationBounds_v "x"))) (Toolkit.Statements.Helpers.integrationBounds_v "m")) (.app1 .arctan (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "c") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "d")
    (.app1 .coth (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "a") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "b") (Toolkit.Statements.Helpers.integrationBounds_v "x"))))))))
  result := (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "e") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "f") (Toolkit.Statements.Helpers.integrationBounds_v "x"))) (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1))) (.app1 .arctan (Toolkit.Statements.Helpers.integrationBounds_add
    (Toolkit.Statements.Helpers.integrationBounds_v "c") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "d") (.app1 .coth (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "a") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "b") (Toolkit.Statements.Helpers.integrationBounds_v "x")))))))) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "f") (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m")
    (Toolkit.Statements.Helpers.integrationBounds_z 1))) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "b")) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "f") (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1))) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))) (Toolkit.Statements.Helpers.integrationBounds_v
    "osrIntegral1")))
  integrals := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "e") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "f") (Toolkit.Statements.Helpers.integrationBounds_v "x"))) (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1))) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add
    (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "c") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "d"))) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "c")) (.app1 .exp (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "a")) (Toolkit.Statements.Helpers.integrationBounds_mul
    (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "b")) (Toolkit.Statements.Helpers.integrationBounds_v "x")))))) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [(Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.eq (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "c") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "d"))) (Toolkit.Statements.Helpers.integrationBounds_z
    2)) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))]
  priority := 105669
  description := "RUBI 5.3.7, source rule 61 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationBounds_source "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:61"
    "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#61" "4.16.1"

end

section
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.7 #19: logarithm of arctangent -/
def rule19 : CRule where
  id := "integration.rubi_5_3_7_r19"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:19"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.app1 .ln (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))))
  independent := ["a", "b", "c"]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))), (.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int 2)))]
  priority := 73110
  description := "RUBI 5.3.7 #19: logarithm of arctangent"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:19", revision := some "441af08fa2c31283f3f8084d4a46e417d87744ab", license := some "MIT" },
    { name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#19", revision := some "61e9c18ea248061cd83c67882f7c91a73cef912d", license := some "MIT" }] }

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.7 #15 -/
def rule15 : CRule where
  id := "integration.rubi_5_3_7_r15"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app1 .ln (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int 2)))]
  priority := 9712
  description := "RUBI 5.3.7 #15"
  provenance := Toolkit.Statements.Helpers.integrationRec122_migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:15" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#15"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := []

/-- RUBI 5.3.7 #17 -/
def rule17_listRule17 : CRule where
  id := "integration.rubi_5_3_7_r17"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9713
  description := "RUBI 5.3.7 #17"
  provenance := Toolkit.Statements.Helpers.integrationRec122_migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:17" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#17"

/-- RUBI 5.3.7 #21 -/
def rule21 : CRule where
  id := "integration.rubi_5_3_7_r21"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:21"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.pow (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "m"]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int 2)))]
  priority := 9714
  description := "RUBI 5.3.7 #21"
  provenance := Toolkit.Statements.Helpers.integrationRec122_migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:21" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#21"

/-- The heads `rule21` uses, with their registered meanings. -/
noncomputable def rule21.heads : List OSR.HeadSem := []

/-- RUBI 5.3.7 #47 -/
def rule49_listRule47 : CRule where
  id := "integration.rubi_5_3_7_r47"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sech (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))]
  priority := 9715
  description := "RUBI 5.3.7 #47"
  provenance := Toolkit.Statements.Helpers.integrationRec122_migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:47" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#47"

/-- The heads `rule49_listRule47` uses, with their registered meanings. -/
noncomputable def rule49_listRule47.heads : List OSR.HeadSem := []

/-- RUBI 5.3.7 #49 -/
def rule51 : CRule where
  id := "integration.rubi_5_3_7_r49"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sech (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))]
  priority := 9716
  description := "RUBI 5.3.7 #49"
  provenance := Toolkit.Statements.Helpers.integrationRec122_migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:49" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#49"

/-- The heads `rule51` uses, with their registered meanings. -/
noncomputable def rule51.heads : List OSR.HeadSem := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.7 #1 -/
def rule1 : CRule where
  id := "integration.rubi_5_3_7_r1"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:1"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "n"]
  priority := 10704
  description := "RUBI 5.3.7 #1"
  provenance := Toolkit.Statements.Helpers.integrationRec131_migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:1" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Statements.Helpers.integrationRec134_repo, locator := legacy, revision := some Toolkit.Statements.Helpers.integrationRec134_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- RUBI 5.3.7 #43 -/
def rule45 : CRule where
  id := "integration.rubi_5_3_7_r43"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:43"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.app1 .sech (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b"]
  priority := 11001
  description := "RUBI 5.3.7 #43"
  provenance := Helpers.migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:43" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#43"

/-- RUBI 5.3.7 #45 -/
def rule47 : CRule where
  id := "integration.rubi_5_3_7_r45"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:45"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "b") (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.app1 .sech (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b"]
  priority := 11002
  description := "RUBI 5.3.7 #45"
  provenance := Helpers.migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:45" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#45"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.7 #13 -/
def rule13 : CRule where
  id := "integration.rubi_5_3_7_r13"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:13"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)]
  priority := 11103
  description := "RUBI 5.3.7 #13"
  provenance := Toolkit.Statements.Helpers.integrationRec135_migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:13" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#13"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.7 #23 -/
def rule23 : CRule where
  id := "integration.rubi_5_3_7_r23"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int 2)))]
  priority := 11835
  description := "RUBI 5.3.7 #23"
  provenance := Toolkit.Statements.Helpers.integrationRec150_migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:23" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#23"

/-- The heads `rule23` uses, with their registered meanings. -/
noncomputable def rule23.heads : List OSR.HeadSem := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.7 #18 -/
def rule18 : CRule where
  id := "integration.rubi_5_3_7_r18"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app1 .arctan (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))) (.int 2)))]
  priority := 17269
  description := "RUBI 5.3.7 #18"
  provenance := Toolkit.Statements.Helpers.integrationRec188_migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:18" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#18"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := []

/-- RUBI 5.3.7 #16 -/
def rule16 : CRule where
  id := "integration.rubi_5_3_7_r16"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctan (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app1 .arctan (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))) (.app1 .ln (.var "x"))) (.app2 .mul (.var "c") (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))) (.int 2)))]
  priority := 17271
  description := "RUBI 5.3.7 #16"
  provenance := Toolkit.Statements.Helpers.integrationRec188_migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:16" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#16"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := []

end

section
open Calculus

/-- RUBI 5.3.7, Toolkit.Statements.Helpers.integrationRecovered_source rule 51 (OSR legacy ID). -/
def rule53_source : CRule where
  id := "integration.source_5_3_7_r51"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:51"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .arctan (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "d") (.app1 .tanh (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))))
  result := (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "x") (.app1 .arctan (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "d") (.app1 .tanh (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b")
    (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "b")) (Toolkit.Statements.Helpers.integrationRecovered_v "osrIntegral1")))
  integrals := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "x") (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "d"))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "c")
    (.app1 .exp (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "a")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "b")) (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))) (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [(.eq (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "d"))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))]
  priority := 105659
  description := "RUBI 5.3.7, source rule 51 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:51"
    "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#51" "4.16.1"

/-- RUBI 5.3.7, Toolkit.Statements.Helpers.integrationRecovered_source rule 53 (OSR legacy ID). -/
def rule55_source : CRule where
  id := "integration.source_5_3_7_r53"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:53"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .arctan (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "d") (.app1 .coth (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))))
  result := (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "x") (.app1 .arctan (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "d") (.app1 .coth (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b")
    (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "b")) (Toolkit.Statements.Helpers.integrationRecovered_v "osrIntegral1")))
  integrals := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "x") (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "d"))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z
    (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "c")) (.app1 .exp (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "a")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "b")) (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))) (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [(.eq (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "d"))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))]
  priority := 105661
  description := "RUBI 5.3.7, source rule 53 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:53"
    "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#53" "4.16.1"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 5.3.7 #5 -/
def rule5 : CRule where
  id := "integration.rubi_5_3_7_r5"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["m", "a", "b", "n"]
  conditions := [.rat (.var "m"),
    .rat (.var "n"),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.var "n")]
  priority := 206447
  description := "RUBI 5.3.7 #5"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:5" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#5"

/-- RUBI 5.3.7 #6 -/
def rule6 : CRule where
  id := "integration.rubi_5_3_7_r6"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["m", "a", "b", "n"]
  conditions := [.rat (.var "m"),
    .rat (.var "n"),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.var "n")]
  priority := 206448
  description := "RUBI 5.3.7 #6"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:6" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#6"

/-- RUBI 5.3.7 #20 -/
def rule20 : CRule where
  id := "integration.rubi_5_3_7_r20"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:20"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.app1 .arctan (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (-1)))) (.app1 .ln (.app1 .arctan (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))))))
  independent := ["a", "b", "c"]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app1 .arctan (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))), (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))) (.int 2)))]
  priority := 206462
  description := "RUBI 5.3.7 #20"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:20" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#20"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := []

/-- RUBI 5.3.7 #25 -/
def rule25 : CRule where
  id := "integration.rubi_5_3_7_r25"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.app1 .arctan (.app2 .add (.var "v") (.app2 .mul (.var "s") (.app2 .root (.var "w") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.var "s")) (.pow (.int 4) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.var "u")),
    ("I2", (.app2 .mul (.var "u") (.app1 .arctan (.var "v"))))]
  independent := ["u", "v", "s", "w"]
  conditions := [.eq (.pow (.var "s") (.int 2)) (.int 1),
    .eq (.var "w") (.app2 .add (.pow (.var "v") (.int 2)) (.int 1)),
    .ne (.var "u") (.int 0),
    .ne (.var "v") (.int 0),
    .ne (.var "s") (.int 0)]
  priority := 206467
  description := "RUBI 5.3.7 #25"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:25" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#25"

/-- RUBI 5.3.7 #26 -/
def rule26 : CRule where
  id := "integration.rubi_5_3_7_r26"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.app1 .arctan (.pow (.app2 .add (.var "v") (.app2 .mul (.var "s") (.app2 .root (.var "w") (.int 2)))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.var "s")) (.pow (.int 4) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.var "u")),
    ("I2", (.app2 .mul (.var "u") (.app1 .arctan (.var "v"))))]
  independent := ["u", "v", "s", "w"]
  conditions := [.eq (.pow (.var "s") (.int 2)) (.int 1),
    .eq (.var "w") (.app2 .add (.pow (.var "v") (.int 2)) (.int 1)),
    .ne (.var "u") (.int 0),
    .ne (.var "v") (.int 0),
    .ne (.var "s") (.int 0)]
  priority := 206468
  description := "RUBI 5.3.7 #26"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:26" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#26"

/-- RUBI 5.3.7 #52 -/
def rule54 : CRule where
  id := "integration.rubi_5_3_7_r52"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:52"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.app2 .mul (.var "b") (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.var "c") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206496
  description := "RUBI 5.3.7 #52"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:52" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#52"

/-- RUBI 5.3.7 #54 -/
def rule56 : CRule where
  id := "integration.rubi_5_3_7_r54"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:54"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.app2 .mul (.var "b") (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206498
  description := "RUBI 5.3.7 #54"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:54" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#54"

/-- RUBI 5.3.7 #60 -/
def rule62 : CRule where
  id := "integration.rubi_5_3_7_r60"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.var "c") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int (-1)),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206504
  description := "RUBI 5.3.7 #60"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:60" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#60"

/-- RUBI 5.3.7 #62 -/
def rule64 : CRule where
  id := "integration.rubi_5_3_7_r62"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:62"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int (-1)),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206506
  description := "RUBI 5.3.7 #62"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:62" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#62"

end

end OSR.Rubi.S5_3_7
