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

/-! # Rubi section 5.1.3: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_1_3

section
open OSR OSR.Calculus

abbrev asin := Expr.app1 .arcsin

abbrev acos := Expr.app1 .arccos

/-- Rubi 5.1.3, release cell 9. -/
def rule9 : CRule where
  id := "integration.release4173_5_1_3_r9"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m:9"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_root (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asin (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n")))
  result := (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.var "x") (Toolkit.Statements.lp51HyperRules_root (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.int (2)))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asin (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n"))) (Toolkit.Statements.lp51HyperRules_pow (.int (2)) (.int (-1)))) (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.var "b") (.var "c")) (.var "n")) (Toolkit.Statements.lp51HyperRules_pow (.int (2)) (.int (-1)))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_root (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_root (Toolkit.Statements.lp51HyperRules_add (.int (1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2)))) (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))) (.var "I1")))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (1)) (Toolkit.Statements.lp51HyperRules_pow (.int (2)) (.int (-1)))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_root (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_root (Toolkit.Statements.lp51HyperRules_add (.int (1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2)))) (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1",(Toolkit.Statements.lp51HyperRules_mul (.var "x") (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asin (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (Toolkit.Statements.lp51HyperRules_add (.var "n") (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (.int (1))))))), ("I2",(Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asin (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_root (Toolkit.Statements.lp51HyperRules_add (.int (1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2)))) (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.var "n") (.int (0))]
  priority := 5247
  description := "Rubi 5.1.3 cell 9 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp51HyperRules_revision, locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#9", license := some "MIT"}]}

/-- Rubi 5.1.3, release cell 10. -/
def rule10 : CRule where
  id := "integration.release4173_5_1_3_r10"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m:10"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_root (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (acos (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n")))
  result := (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.var "x") (Toolkit.Statements.lp51HyperRules_root (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.int (2)))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (acos (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n"))) (Toolkit.Statements.lp51HyperRules_pow (.int (2)) (.int (-1)))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.var "b") (.var "c")) (.var "n")) (Toolkit.Statements.lp51HyperRules_pow (.int (2)) (.int (-1)))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_root (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_root (Toolkit.Statements.lp51HyperRules_add (.int (1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2)))) (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))) (.var "I1"))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (1)) (Toolkit.Statements.lp51HyperRules_pow (.int (2)) (.int (-1)))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_root (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_root (Toolkit.Statements.lp51HyperRules_add (.int (1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2)))) (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1",(Toolkit.Statements.lp51HyperRules_mul (.var "x") (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (acos (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (Toolkit.Statements.lp51HyperRules_add (.var "n") (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (.int (1))))))), ("I2",(Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (acos (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_root (Toolkit.Statements.lp51HyperRules_add (.int (1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2)))) (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.var "n") (.int (0))]
  priority := 5248
  description := "Rubi 5.1.3 cell 10 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp51HyperRules_revision, locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#10", license := some "MIT"}]}

/-- Rubi 5.1.3, release cell 11. -/
def rule11 : CRule where
  id := "integration.release4173_5_1_3_r11"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m:11"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.var "p")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asin (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n")))
  result := (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.var "x") (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.var "p"))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asin (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n"))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (.var "d")) (.var "p")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (.var "I1"))) (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.var "b") (.var "c")) (.var "n")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.var "p")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.int (1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2)))) (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.var "p")) (.int (-1))))) (.var "I2"))))
  integrals := [("I1",(Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (Toolkit.Statements.lp51HyperRules_add (.var "p") (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (.int (1))))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asin (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n")))), ("I2",(Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.var "x") (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.int (1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2)))) (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (Toolkit.Statements.lp51HyperRules_add (.var "p") (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (.int (1))) (Toolkit.Statements.lp51HyperRules_pow (.int (2)) (.int (-1))))))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asin (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (Toolkit.Statements.lp51HyperRules_add (.var "n") (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (.int (1)))))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.eq (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.var "n") (.int (0)), .gt (.var "p") (.int (0)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 5249
  description := "Rubi 5.1.3 cell 11 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp51HyperRules_revision, locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#11", license := some "MIT"}]}

/-- Rubi 5.1.3, release cell 12. -/
def rule12 : CRule where
  id := "integration.release4173_5_1_3_r12"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m:12"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.var "p")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (acos (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n")))
  result := (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.var "x") (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.var "p"))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (acos (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n"))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (.var "d")) (.var "p")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (.var "I1"))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.var "b") (.var "c")) (.var "n")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.var "p")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.int (1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2)))) (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.var "p")) (.int (-1))))) (.var "I2")))
  integrals := [("I1",(Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (Toolkit.Statements.lp51HyperRules_add (.var "p") (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (.int (1))))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (acos (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n")))), ("I2",(Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.var "x") (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.int (1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2)))) (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (Toolkit.Statements.lp51HyperRules_add (.var "p") (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (.int (1))) (Toolkit.Statements.lp51HyperRules_pow (.int (2)) (.int (-1))))))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (acos (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (Toolkit.Statements.lp51HyperRules_add (.var "n") (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (.int (1)))))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.eq (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.var "n") (.int (0)), .gt (.var "p") (.int (0)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 5250
  description := "Rubi 5.1.3 cell 12 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp51HyperRules_revision, locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#12", license := some "MIT"}]}

/-- Rubi 5.1.3, release cell 15. -/
def rule15 : CRule where
  id := "integration.release4173_5_1_3_r15"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m:15"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.var "p")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asin (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n")))
  result := (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (.var "x")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (Toolkit.Statements.lp51HyperRules_add (.var "p") (.int (1))))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asin (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n"))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (.var "d")) (Toolkit.Statements.lp51HyperRules_add (.var "p") (.int (1)))) (.int (-1)))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (.var "p")) (.int (3))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (.var "d")) (Toolkit.Statements.lp51HyperRules_add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.var "b") (.var "c")) (.var "n")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (Toolkit.Statements.lp51HyperRules_add (.var "p") (.int (1)))) (.int (-1)))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.var "p")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.int (1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2)))) (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.var "p")) (.int (-1))))) (.var "I2")))
  integrals := [("I1",(Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (Toolkit.Statements.lp51HyperRules_add (.var "p") (.int (1)))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asin (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n")))), ("I2",(Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.var "x") (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.int (1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2)))) (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (Toolkit.Statements.lp51HyperRules_add (.var "p") (Toolkit.Statements.lp51HyperRules_mul (.int (1)) (Toolkit.Statements.lp51HyperRules_pow (.int (2)) (.int (-1))))))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asin (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (Toolkit.Statements.lp51HyperRules_add (.var "n") (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (.int (1)))))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.eq (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.var "n") (.int (0)), .gt (.int (-1)) (.var "p"), .ne (.var "p") (Toolkit.Statements.lp51HyperRules_mul (.int (-3)) (Toolkit.Statements.lp51HyperRules_pow (.int (2)) (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 5253
  description := "Rubi 5.1.3 cell 15 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp51HyperRules_revision, locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#15", license := some "MIT"}]}

/-- Rubi 5.1.3, release cell 16. -/
def rule16 : CRule where
  id := "integration.release4173_5_1_3_r16"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m:16"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.var "p")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (acos (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n")))
  result := (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (.var "x")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (Toolkit.Statements.lp51HyperRules_add (.var "p") (.int (1))))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (acos (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n"))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (.var "d")) (Toolkit.Statements.lp51HyperRules_add (.var "p") (.int (1)))) (.int (-1)))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (.var "p")) (.int (3))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (.var "d")) (Toolkit.Statements.lp51HyperRules_add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))) (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.var "b") (.var "c")) (.var "n")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (Toolkit.Statements.lp51HyperRules_add (.var "p") (.int (1)))) (.int (-1)))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.var "p")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.int (1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2)))) (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.var "p")) (.int (-1))))) (.var "I2"))))
  integrals := [("I1",(Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (Toolkit.Statements.lp51HyperRules_add (.var "p") (.int (1)))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (acos (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n")))), ("I2",(Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.var "x") (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.int (1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2)))) (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (Toolkit.Statements.lp51HyperRules_add (.var "p") (Toolkit.Statements.lp51HyperRules_mul (.int (1)) (Toolkit.Statements.lp51HyperRules_pow (.int (2)) (.int (-1))))))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (acos (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (Toolkit.Statements.lp51HyperRules_add (.var "n") (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (.int (1)))))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.eq (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.var "n") (.int (0)), .gt (.int (-1)) (.var "p"), .ne (.var "p") (Toolkit.Statements.lp51HyperRules_mul (.int (-3)) (Toolkit.Statements.lp51HyperRules_pow (.int (2)) (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 5254
  description := "Rubi 5.1.3 cell 16 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp51HyperRules_revision, locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#16", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule22 : CRule where
  id := "integration.release4173_5_1_3_r22"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m:22"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (2)))) (.pow (.var "x") (.int (2))))) (.int (2)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int (1)))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "p")) (.pow (.pow (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (2)))) (.pow (.var "x") (.int (2))))) (.var "p")) (.int (-1))))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (2)))) (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int (1))) (.pow (.int (2)) (.int (-1))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.int (-1)) (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  priority := 5258
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#22", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.1.3 #1 -/
def rule3 : CRule where
  id := "integration.rubi_5_1_3_r1"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:1"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x")))))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 12308
  description := "RUBI 5.1.3 #1"
  provenance := Toolkit.Statements.Helpers.integrationRec171_migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:1" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#1"

/-- RUBI 5.1.3 #15 -/
def rule21 : CRule where
  id := "integration.rubi_5_1_3_r15"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1))))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "p", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 12309
  description := "RUBI 5.1.3 #15"
  provenance := Toolkit.Statements.Helpers.integrationRec171_migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:15" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#15"

/-- RUBI 5.1.3 #2 -/
def rule4 : CRule where
  id := "integration.rubi_5_1_3_r2"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:2"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 12318
  description := "RUBI 5.1.3 #2"
  provenance := Toolkit.Statements.Helpers.integrationRec171_migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:2" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#2"

/-- RUBI 5.1.3 #16 -/
def rule22_listRule16 : CRule where
  id := "integration.rubi_5_1_3_r16"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1))))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "p", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 12319
  description := "RUBI 5.1.3 #16"
  provenance := Toolkit.Statements.Helpers.integrationRec171_migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:16" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#16"

/-- RUBI 5.1.3 #4 -/
def rule6 : CRule where
  id := "integration.rubi_5_1_3_r4"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 12329
  description := "RUBI 5.1.3 #4"
  provenance := Toolkit.Statements.Helpers.integrationRec171_migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:4" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#4"

/-- RUBI 5.1.3 #3 -/
def rule5 : CRule where
  id := "integration.rubi_5_1_3_r3"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 12339
  description := "RUBI 5.1.3 #3"
  provenance := Toolkit.Statements.Helpers.integrationRec171_migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:3" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#3"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.1.3 #14 -/
def rule18 : CRule where
  id := "integration.rubi_5_1_3_r14"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:14"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .csc (.var "x"))))]
  substs := [("I1", (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 19087
  description := "RUBI 5.1.3 #14"
  provenance := Toolkit.Statements.Helpers.integrationRec194_migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:14" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#14"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.1.3 #13 -/
def rule17 : CRule where
  id := "integration.rubi_5_1_3_r13"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:13"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .sec (.var "x"))))]
  substs := [("I1", (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 19340
  description := "RUBI 5.1.3 #13"
  provenance := Toolkit.Statements.Helpers.integrationRec195_migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:13" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#13"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 5.1.3 #9 -/
def rule13 : CRule where
  id := "integration.rubi_5_1_3_r9"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "n", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "n") (.int 0)]
  priority := 205906
  description := "RUBI 5.1.3 #9"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:9" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#9"

/-- RUBI 5.1.3 #10 -/
def rule14 : CRule where
  id := "integration.rubi_5_1_3_r10"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "n", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "n") (.int 0)]
  priority := 205907
  description := "RUBI 5.1.3 #10"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:10" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#10"

/-- RUBI 5.1.3 #17 -/
def rule23 : CRule where
  id := "integration.rubi_5_1_3_r17"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:17"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app1 .cos (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .gt (.app2 .mul (.int 2) (.var "p")) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205914
  description := "RUBI 5.1.3 #17"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:17" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#17"

/-- RUBI 5.1.3 #18 -/
def rule24 : CRule where
  id := "integration.rubi_5_1_3_r18"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:18"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app1 .sin (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .gt (.app2 .mul (.int 2) (.var "p")) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205915
  description := "RUBI 5.1.3 #18"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:18" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#18"

/-- RUBI 5.1.3 #19 -/
def rule27 : CRule where
  id := "integration.rubi_5_1_3_r19"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "p"),
    .or (.gt (.var "p") (.int 0)) (.int (.var "n")),
    .or (.gt (.var "p") (.int 0)) (.gt (.var "n") (.int 0))]
  priority := 205918
  description := "RUBI 5.1.3 #19"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:19" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#19"

/-- RUBI 5.1.3 #20 -/
def rule28 : CRule where
  id := "integration.rubi_5_1_3_r20"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "p"),
    .or (.gt (.var "p") (.int 0)) (.int (.var "n")),
    .or (.gt (.var "p") (.int 0)) (.gt (.var "n") (.int 0))]
  priority := 205919
  description := "RUBI 5.1.3 #20"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:20" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#20"

/-- RUBI 5.1.3 #21 -/
def rule29 : CRule where
  id := "integration.rubi_5_1_3_r21"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  priority := 205920
  description := "RUBI 5.1.3 #21"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:21" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#21"

/-- RUBI 5.1.3 #22 -/
def rule30 : CRule where
  id := "integration.rubi_5_1_3_r22"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  priority := 205921
  description := "RUBI 5.1.3 #22"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:22" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#22"

/-- RUBI 5.1.3 #23 -/
def rule31 : CRule where
  id := "integration.rubi_5_1_3_r23"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.var "g")) (.pow (.var "e") (.int (-1)))) (.var "q")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "q")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["d", "e", "p", "f", "g", "q", "a", "b", "c", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .nint (.var "p"),
    .int (.app2 .mul (.int 2) (.var "q")),
    .nint (.var "q"),
    .ge (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "q"))) (.int 0),
    .gt (.pow (.var "d") (.int 2)) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205922
  description := "RUBI 5.1.3 #23"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:23" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#23"

/-- RUBI 5.1.3 #24 -/
def rule32 : CRule where
  id := "integration.rubi_5_1_3_r24"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.var "g")) (.pow (.var "e") (.int (-1)))) (.var "q")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "q")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["d", "e", "p", "f", "g", "q", "a", "b", "c", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .nint (.var "p"),
    .int (.app2 .mul (.int 2) (.var "q")),
    .nint (.var "q"),
    .ge (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "q"))) (.int 0),
    .gt (.pow (.var "d") (.int 2)) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205923
  description := "RUBI 5.1.3 #24"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:24" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#24"

/-- RUBI 5.1.3 #25 -/
def rule33 : CRule where
  id := "integration.rubi_5_1_3_r25"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "q")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "q")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["d", "e", "p", "f", "g", "q", "a", "b", "c", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .nint (.var "p"),
    .int (.app2 .mul (.int 2) (.var "q")),
    .nint (.var "q"),
    .ge (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "q"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205924
  description := "RUBI 5.1.3 #25"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:25" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#25"

/-- RUBI 5.1.3 #26 -/
def rule34 : CRule where
  id := "integration.rubi_5_1_3_r26"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "q")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "q")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["d", "e", "p", "f", "g", "q", "a", "b", "c", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .nint (.var "p"),
    .int (.app2 .mul (.int 2) (.var "q")),
    .nint (.var "q"),
    .ge (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "q"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205925
  description := "RUBI 5.1.3 #26"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:26" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#26"

end

end OSR.Rubi.S5_1_3
