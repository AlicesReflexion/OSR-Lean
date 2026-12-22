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

/-! # Rubi section 7.1.3: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_1_3

section
open OSR OSR.Calculus

abbrev asinh := Expr.app1 .arcsinh

/-- Rubi 7.1.3, release cell 5. -/
def rule5 : CRule where
  id := "integration.release4173_7_1_3_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m:5"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_root (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asinh (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n")))
  result := (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.var "x") (Toolkit.Statements.lp51HyperRules_root (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.int (2)))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asinh (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n"))) (Toolkit.Statements.lp51HyperRules_pow (.int (2)) (.int (-1)))) (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.var "b") (.var "c")) (.var "n")) (Toolkit.Statements.lp51HyperRules_pow (.int (2)) (.int (-1)))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_root (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_root (Toolkit.Statements.lp51HyperRules_add (.int (1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2))) (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))) (.var "I1")))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (1)) (Toolkit.Statements.lp51HyperRules_pow (.int (2)) (.int (-1)))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_root (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_root (Toolkit.Statements.lp51HyperRules_add (.int (1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2))) (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1",(Toolkit.Statements.lp51HyperRules_mul (.var "x") (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asinh (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (Toolkit.Statements.lp51HyperRules_add (.var "n") (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (.int (1))))))), ("I2",(Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asinh (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_root (Toolkit.Statements.lp51HyperRules_add (.int (1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2))) (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.var "e") (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2))) (.var "d")), .gt (.var "n") (.int (0))]
  priority := 6291
  description := "Rubi 7.1.3 cell 5 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp51HyperRules_revision, locator := "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m#5", license := some "MIT"}]}

/-- Rubi 7.1.3, release cell 6. -/
def rule6 : CRule where
  id := "integration.release4173_7_1_3_r6"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m:6"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.var "p")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asinh (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n")))
  result := (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.var "x") (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.var "p"))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asinh (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n"))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (.var "d")) (.var "p")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (.var "I1"))) (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.var "b") (.var "c")) (.var "n")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.var "p")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.int (1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2))) (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.var "p")) (.int (-1))))) (.var "I2"))))
  integrals := [("I1",(Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (Toolkit.Statements.lp51HyperRules_add (.var "p") (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (.int (1))))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asinh (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n")))), ("I2",(Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.var "x") (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.int (1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2))) (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (Toolkit.Statements.lp51HyperRules_add (.var "p") (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (.int (1))) (Toolkit.Statements.lp51HyperRules_pow (.int (2)) (.int (-1))))))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asinh (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (Toolkit.Statements.lp51HyperRules_add (.var "n") (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (.int (1)))))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.eq (.var "e") (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2))) (.var "d")), .gt (.var "n") (.int (0)), .gt (.var "p") (.int (0)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 6292
  description := "Rubi 7.1.3 cell 6 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp51HyperRules_revision, locator := "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m#6", license := some "MIT"}]}

/-- Rubi 7.1.3, release cell 8. -/
def rule8 : CRule where
  id := "integration.release4173_7_1_3_r8"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m:8"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.var "p")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asinh (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n")))
  result := (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (.var "x")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (Toolkit.Statements.lp51HyperRules_add (.var "p") (.int (1))))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asinh (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n"))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (.var "d")) (Toolkit.Statements.lp51HyperRules_add (.var "p") (.int (1)))) (.int (-1)))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_add (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (.var "p")) (.int (3))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (.var "d")) (Toolkit.Statements.lp51HyperRules_add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.var "b") (.var "c")) (.var "n")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_mul (.int (2)) (Toolkit.Statements.lp51HyperRules_add (.var "p") (.int (1)))) (.int (-1)))) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.var "p")) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.int (1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2))) (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (.var "p")) (.int (-1))))) (.var "I2")))
  integrals := [("I1",(Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "d") (Toolkit.Statements.lp51HyperRules_mul (.var "e") (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (Toolkit.Statements.lp51HyperRules_add (.var "p") (.int (1)))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asinh (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (.var "n")))), ("I2",(Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_mul (.var "x") (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.int (1)) (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2))) (Toolkit.Statements.lp51HyperRules_pow (.var "x") (.int (2))))) (Toolkit.Statements.lp51HyperRules_add (.var "p") (Toolkit.Statements.lp51HyperRules_mul (.int (1)) (Toolkit.Statements.lp51HyperRules_pow (.int (2)) (.int (-1))))))) (Toolkit.Statements.lp51HyperRules_pow (Toolkit.Statements.lp51HyperRules_add (.var "a") (Toolkit.Statements.lp51HyperRules_mul (.var "b") (asinh (Toolkit.Statements.lp51HyperRules_mul (.var "c") (.var "x"))))) (Toolkit.Statements.lp51HyperRules_add (.var "n") (Toolkit.Statements.lp51HyperRules_mul (.int (-1)) (.int (1)))))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.eq (.var "e") (Toolkit.Statements.lp51HyperRules_mul (Toolkit.Statements.lp51HyperRules_pow (.var "c") (.int (2))) (.var "d")), .gt (.var "n") (.int (0)), .gt (.int (-1)) (.var "p"), .ne (.var "p") (Toolkit.Statements.lp51HyperRules_mul (.int (-3)) (Toolkit.Statements.lp51HyperRules_pow (.int (2)) (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 6294
  description := "Rubi 7.1.3 cell 8 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp51HyperRules_revision, locator := "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m#8", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule11 : CRule where
  id := "integration.release4173_7_1_3_r11"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m:11"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int (1)) (.app2 .mul (.pow (.var "c") (.int (2))) (.pow (.var "x") (.int (2))))) (.int (2))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int (1)))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "p")) (.pow (.pow (.app2 .add (.int (1)) (.app2 .mul (.pow (.var "c") (.int (2))) (.pow (.var "x") (.int (2))))) (.var "p")) (.int (-1))))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.int (1)) (.app2 .mul (.pow (.var "c") (.int (2))) (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int (1))) (.pow (.int (2)) (.int (-1))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")), .gt (.int (-1)) (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  priority := 6296
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m#11", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.1.3 #2 -/
def rule3 : CRule where
  id := "integration.rubi_7_1_3_r2"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:2"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "n") (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 12305
  description := "RUBI 7.1.3 #2"
  provenance := Toolkit.Statements.Helpers.integrationRec171_migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:2" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m#2"

/-- RUBI 7.1.3 #1 -/
def rule2 : CRule where
  id := "integration.rubi_7_1_3_r1"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:1"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x")))))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 12334
  description := "RUBI 7.1.3 #1"
  provenance := Toolkit.Statements.Helpers.integrationRec171_migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:1" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m#1"

/-- RUBI 7.1.3 #8 -/
def rule11_listRule8 : CRule where
  id := "integration.rubi_7_1_3_r8"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1))))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "p", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.int (-1)) (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 12335
  description := "RUBI 7.1.3 #8"
  provenance := Toolkit.Statements.Helpers.integrationRec171_migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:8" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m#8"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.1.3 #7 -/
def rule9 : CRule where
  id := "integration.rubi_7_1_3_r7"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:7"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .sech (.var "x"))))]
  substs := [("I1", (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 19374
  description := "RUBI 7.1.3 #7"
  provenance := Toolkit.Statements.Helpers.integrationRec195_migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:7" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m#7"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 7.1.3 #5 -/
def rule7 : CRule where
  id := "integration.rubi_7_1_3_r5"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "n", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "n") (.int 0)]
  priority := 207004
  description := "RUBI 7.1.3 #5"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:5" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m#5"

/-- RUBI 7.1.3 #9 -/
def rule12 : CRule where
  id := "integration.rubi_7_1_3_r9"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app1 .cosh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.app2 .mul (.int 2) (.var "p")),
    .gt (.app2 .mul (.int 2) (.var "p")) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207008
  description := "RUBI 7.1.3 #9"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:9" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m#9"

/-- RUBI 7.1.3 #10 -/
def rule14 : CRule where
  id := "integration.rubi_7_1_3_r10"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.ne (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "p"),
    .or (.gt (.var "p") (.int 0)) (.int (.var "n")),
    .or (.gt (.var "p") (.int 0)) (.gt (.var "n") (.int 0))]
  priority := 207010
  description := "RUBI 7.1.3 #10"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:10" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m#10"

/-- RUBI 7.1.3 #11 -/
def rule15 : CRule where
  id := "integration.rubi_7_1_3_r11"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  priority := 207011
  description := "RUBI 7.1.3 #11"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:11" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m#11"

/-- RUBI 7.1.3 #12 -/
def rule16 : CRule where
  id := "integration.rubi_7_1_3_r12"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.var "g")) (.pow (.var "e") (.int (-1)))) (.var "q")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "q")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["d", "e", "p", "f", "g", "q", "a", "b", "c", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .nint (.var "p"),
    .int (.app2 .mul (.int 2) (.var "q")),
    .nint (.var "q"),
    .ge (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "q"))) (.int 0),
    .gt (.var "d") (.int 0),
    .gt (.int 0) (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207012
  description := "RUBI 7.1.3 #12"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:12" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m#12"

/-- RUBI 7.1.3 #13 -/
def rule17 : CRule where
  id := "integration.rubi_7_1_3_r13"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "q")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "q")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["d", "e", "p", "f", "g", "q", "a", "b", "c", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 0),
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
  priority := 207013
  description := "RUBI 7.1.3 #13"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:13" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m#13"

end

end OSR.Rubi.S7_1_3
