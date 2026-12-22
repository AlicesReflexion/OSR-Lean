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

/-! # Rubi section 1.1.2.7: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_7

section
open OSR OSR.Calculus Filter Topology

def rule10 : CRule where
  id := "integration.release4173_1_1_2_7_r10"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:10"
  x := "x"
  shape := .antideriv
  body := .app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))
  result := .app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.int (-1)))
  integrals := []
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0)), .eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int (2)) (.var "p"))) (.int (2))) (.int (0)),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 470
  description := "Closed primitive for a product of polynomial powers under source parameter relations."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#10", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rule2 : CRule where
  id := "integration.release4173_1_1_2_7_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:2"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (-1)))
  result := .app2 .add (.app2 .mul (.var "c") (.var "I1")) (.app2 .mul (.var "d") (.var "I2"))
  integrals := [("I1",.app2 .mul (.int (1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (-1)))), ("I2",.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (-1))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0))]
  independent := ["a", "b", "c", "d"]
  priority := 462
  description := "Split a rational integrand into two weighted residual integrals."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rule55 : CRule where
  id := "integration.release4173_1_1_2_7_r55"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:55"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))
  result := .app2 .add (.app2 .mul (.var "c") (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "d") (.var "I2")))
  integrals := [("I1",.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p")) (.pow (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2)))) (.pow (.var "x") (.int (2))))) (.int (-1)))), ("I2",.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))) (.pow (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2)))) (.pow (.var "x") (.int (2))))) (.int (-1))))]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  independent := ["a", "b", "c", "d", "p"]
  priority := 514
  description := "Decompose a weighted algebraic integrand into two residual primitives."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#55", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rule1 : CRule where
  id := "integration.release4173_1_1_2_7_r1"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:1"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (-1)))
  result := .app2 .mul (.app2 .mul (.pow (.var "c") (.int (2))) (.pow (.var "a") (.int (-1)))) (.var "I1")
  integrals := [("I1",.app2 .mul (.int (1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.int (-1))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0)),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d"]
  priority := 461
  description := "Decompose a weighted algebraic integrand through residual primitives."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#1", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rule3 : CRule where
  id := "integration.release4173_1_1_2_7_r3"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:3"
  x := "x"
  shape := .antideriv
  body := .app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.int (3)) (.pow (.int (2)) (.int (-1))))) (.int (-1)))
  result := .app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int 2))) (.int (-1)))
  integrals := []
  conditions := []
  independent := ["a", "b", "c", "d"]
  priority := 463
  description := "Integrate a quadratic power or reduce it to the printed residual using its source coefficient and exponent constraints."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#3", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule4 : CRule where
  id := "integration.release4173_1_1_2_7_r4"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:4"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "b")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (3)))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1)))))]
  conditions := [.gt (.int (-1)) (.var "p"), .ne (.var "p") (.app2 .mul (.int (-3)) (.pow (.int (2)) (.int (-1)))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d", "p"]
  priority := 464
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#4", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule7 : CRule where
  id := "integration.release4173_1_1_2_7_r7"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:7"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int (2))) (.app2 .add (.var "p") (.int (2)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1)))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "p"),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d", "p"]
  priority := 467
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#7", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule8 : CRule where
  id := "integration.release4173_1_1_2_7_r8"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:8"
  x := "x"
  shape := .antideriv
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int (1)))) (.int (-1))))
  integrals := []
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0)), .eq (.app2 .add (.var "n") (.var "p")) (.int (0)),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "d", "n", "p"]
  priority := 468
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#8", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule16 : CRule where
  id := "integration.release4173_1_1_2_7_r16"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:16"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int (2)) (.var "p"))) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "c")) (.var "p")) (.pow (.app2 .mul (.pow (.var "d") (.int (2))) (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int (2)) (.var "p"))) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0)), .gt (.var "p") (.int (0)), .or (.ge (.var "n") (.int (-2))) (.eq (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int (1))) (.int (0))), .or (.ge (.int (0)) (.var "n")) (.eq (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int (1))) (.int (0))), .ne (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int (2)) (.var "p"))) (.int (1))) (.int (0)), .int (.app2 .mul (.int (2)) (.var "p")),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d", "n", "p"]
  priority := 476
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#16", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule19 : CRule where
  id := "integration.release4173_1_1_2_7_r19"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:19"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int (2)) (.var "p"))) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app2 .add (.var "n") (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int (2)) (.var "p"))) (.int (1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0)), .gt (.var "n") (.int (0)), .ne (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int (2)) (.var "p"))) (.int (1))) (.int (0)), .int (.app2 .mul (.int (2)) (.var "p")),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "d", "n", "p"]
  priority := 479
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#19", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule20 : CRule where
  id := "integration.release4173_1_1_2_7_r20"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:20"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int (2)) (.var "p"))) (.int (2))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0)), .gt (.int (0)) (.var "n"), .ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int (1))) (.int (0)), .int (.app2 .mul (.int (2)) (.var "p")),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "d", "n", "p"]
  priority := 480
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#20", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule30 : CRule where
  id := "integration.release4173_1_1_2_7_r30"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:30"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .add (.var "n") (.int (1))) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (1)))) (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (-1)))))]
  conditions := [.int (.var "n"), .gt (.int (-1)) (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d", "n"]
  priority := 490
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#30", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule31 : CRule where
  id := "integration.release4173_1_1_2_7_r31"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:31"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2))))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "d") (.int (2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "c")) (.var "d")) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (-1)))))]
  conditions := [.gt (.var "n") (.int (1)),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d", "n"]
  priority := 491
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#31", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule32 : CRule where
  id := "integration.release4173_1_1_2_7_r32"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:32"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .add (.var "n") (.int (1))) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (1)))) (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (-1)))))]
  conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d", "n"]
  priority := 492
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#32", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule37 : CRule where
  id := "integration.release4173_1_1_2_7_r37"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:37"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "b")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (3))) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "b")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))))]
  conditions := [.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int (2)) (.var "p"))) (.int (2))) (.int (0)), .gt (.int (-1)) (.var "p"),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d", "n", "p"]
  priority := 497
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#37", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule41 : CRule where
  id := "integration.release4173_1_1_2_7_r41"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:41"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .add (.var "n") (.int (1))) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))))]
  conditions := [.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))) (.int (0)),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "d", "n", "p"]
  priority := 501
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#41", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.2 #40 -/
def rule17 : CRule where
  id := "integration.rubi_1_2_1_2_r40"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["d", "e", "m", "a", "c", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0),
    .gt (.int 1) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 200651
  description := "RUBI 1.2.1.2 #40"
  provenance := OSR.Rubi.Stated.Common.migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:40" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#40"

/-- An earlier transcription of RUBI 1.2.1.2 #40 that lacks a condition or has another form of one; `rule17`
is the exported rule. -/
def rule17_superseded : CRule where
  id := "integration.rubi_1_2_1_2_r40"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "c", "d", "e", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0),
    .int (.app2 .mul (.int 2) (.var "p"))]
  priority := 3240
  description := "RUBI 1.2.1.2 #40"
  provenance := Toolkit.Statements.Helpers.integrationRec13_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:40" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#40"

def rule18 : CRule where
  id := "integration.rubi_1_2_1_2_r42"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.app2 .add (.var "m") (.var "p"))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "c", "d", "e", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 1),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 3260
  description := "RUBI 1.2.1.2 #42"
  provenance := Toolkit.Statements.Helpers.integrationRec13_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:42" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#42"

def rule20_listRule46Section1_2_1_2 : CRule where
  id := "integration.rubi_1_2_1_2_r46"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "p", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int 0) (.var "m"),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 3300
  description := "RUBI 1.2.1.2 #46"
  provenance := Toolkit.Statements.Helpers.integrationRec13_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:46" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#46"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.2 #36 -/
def rule15 : CRule where
  id := "integration.rubi_1_2_1_2_r36"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "p")) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "c", "d", "e", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "p") (.int 0),
    .or (.gt (.int (-2)) (.var "m")) (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 18325
  description := "RUBI 1.2.1.2 #36"
  provenance := Toolkit.Statements.Helpers.integrationRec192_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:36" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#36"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.2 #98 -/
def rule38 : CRule where
  id := "integration.rubi_1_2_1_2_r98"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:98"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "c", "d", "e"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 19334
  description := "RUBI 1.2.1.2 #98"
  provenance := Toolkit.Statements.Helpers.integrationRec195_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:98" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#98"

/-- RUBI 1.2.1.2 #34 -/
def rule21 : CRule where
  id := "integration.rubi_1_2_1_2_r34"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:34"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 19400
  description := "RUBI 1.2.1.2 #34"
  provenance := Toolkit.Statements.Helpers.integrationRec195_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:34" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#34"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.2 #12 -/
def rule4_listRule12Section1_2_1_2 : CRule where
  id := "integration.rubi_1_2_1_2_r12"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "c", "d", "e", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 1540
  description := "RUBI 1.2.1.2 #12"
  provenance := Toolkit.Statements.Helpers.integrationRec5_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:12" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#12"

end

section
open Calculus

/-- RUBI 1.1.2.7, Toolkit.Statements.Helpers.integrationRecovered_source rule 47 (OSR legacy ID). -/
def rule38_source : CRule where
  id := "integration.source_1_1_2_7_r47"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:47"
  x := "x"
  shape := .antiderivSubst
  body := (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 1) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "d") (Toolkit.Statements.Helpers.integrationRecovered_v "x"))) (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_v
    "x") (Toolkit.Statements.Helpers.integrationRecovered_z 2)))) (Toolkit.Statements.Helpers.integrationRecovered_z 2))) (Toolkit.Statements.Helpers.integrationRecovered_z (-1))))
  result := (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 1) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_z 2))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_pow
    (Toolkit.Statements.Helpers.integrationRecovered_v "d") (Toolkit.Statements.Helpers.integrationRecovered_z 2)))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_v "x") (Toolkit.Statements.Helpers.integrationRecovered_z 2)))) (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))))]
  substs := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_v "d")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "b")) (Toolkit.Statements.Helpers.integrationRecovered_v "c")) (Toolkit.Statements.Helpers.integrationRecovered_v
    "x"))) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_v "x") (Toolkit.Statements.Helpers.integrationRecovered_z 2)))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 100458
  description := "RUBI 1.1.2.7, source rule 47 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:47"
    "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#38" "61e9c18ea248061cd83c67882f7c91a73cef912d"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.2.7 #18 -/
def rule5 : CRule where
  id := "integration.rubi_1_1_2_7_r18"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.var "c") (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))]
  independent := ["c", "d", "a", "b", "p"]
  conditions := [.gt (.var "p") (.int (-1)),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200639
  description := "RUBI 1.1.2.7 #18"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:18" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#18"

/-- RUBI 1.1.2.7 #6 -/
def rule6 : CRule where
  id := "integration.rubi_1_1_2_7_r6"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "x"))) (.var "p"))))]
  independent := ["c", "d", "n", "a", "b", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0)),
    .or (.int (.var "p")) (.nint (.var "n")),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200640
  description := "RUBI 1.1.2.7 #6"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:6" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#6"

/-- RUBI 1.1.2.7 #20 -/
def rule9 : CRule where
  id := "integration.rubi_1_1_2_7_r20"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "n") (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["c", "d", "n", "a", "b", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .int (.app2 .add (.var "n") (.var "p")),
    .gt (.app2 .add (.var "n") (.var "p")) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200643
  description := "RUBI 1.1.2.7 #20"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:20" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#20"

/-- RUBI 1.1.2.7 #21 -/
def rule11 : CRule where
  id := "integration.rubi_1_1_2_7_r21"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["c", "d", "n", "a", "b", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .int (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)),
    .or (.gt (.int (-1)) (.var "n")) (.gt (.app2 .add (.var "n") (.var "p")) (.int 0)),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200645
  description := "RUBI 1.1.2.7 #21"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:21" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#21"

/-- RUBI 1.1.2.7 #22 -/
def rule12 : CRule where
  id := "integration.rubi_1_1_2_7_r22"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.var "d")) (.pow (.var "c") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "c") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.int (-1))))))]
  independent := ["c", "d", "n", "a", "b"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 2),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200646
  description := "RUBI 1.1.2.7 #22"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:22" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#22"

/-- RUBI 1.1.2.7 #23 -/
def rule13 : CRule where
  id := "integration.rubi_1_1_2_7_r23"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.int (-1)) (.var "n")) (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.var "d") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 3)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .add (.var "n") (.int 1))) (.pow (.var "b") (.app2 .add (.var "n") (.int 2)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.pow (.var "d") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 2))) (.pow (.pow (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.int 2) (.app2 .add (.app2 .mul (.int (-1)) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.int (-1)) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.app2 .mul (.int (-1)) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))]
  independent := ["c", "d", "n", "a", "b", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .eq (.app2 .add (.var "n") (.var "p")) (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200647
  description := "RUBI 1.1.2.7 #23"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:23" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#23"

/-- RUBI 1.1.2.7 #14 -/
def rule14 : CRule where
  id := "integration.rubi_1_1_2_7_r14"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "n") (.var "p"))) (.pow (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "n")) (.int (-1)))))]
  independent := ["c", "d", "n", "a", "b", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .int (.var "n"),
    .rat (.var "p"),
    .or (.gt (.app2 .mul (.int (-1)) (.var "n")) (.int 0)) (.gt (.app2 .mul (.int (-1)) (.var "n")) (.var "p")),
    .or (.gt (.app2 .mul (.int (-1)) (.var "n")) (.int 0)) (.gt (.int 0) (.app2 .mul (.int (-1)) (.var "n"))),
    .or (.gt (.var "p") (.app2 .mul (.int (-1)) (.var "n"))) (.gt (.app2 .mul (.int (-1)) (.var "n")) (.var "p")),
    .or (.gt (.var "p") (.app2 .mul (.int (-1)) (.var "n"))) (.gt (.int 0) (.app2 .mul (.int (-1)) (.var "n"))),
    .ne (.var "n") (.int 2),
    .ne (.var "n") (.int (-1)),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200648
  description := "RUBI 1.1.2.7 #14"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:14" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#14"

/-- RUBI 1.1.2.7 #31 -/
def rule22 : CRule where
  id := "integration.rubi_1_1_2_7_r31"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .add (.var "p") (.int 1))) (.pow (.var "c") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.pow (.var "c") (.int (-1)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "d") (.int (-1))))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))) (.app2 .add (.var "n") (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "x"))) (.var "p"))))]
  independent := ["c", "d", "n", "a", "b", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .or (.int (.var "n")) (.gt (.var "c") (.int 0)),
    .gt (.var "a") (.int 0),
    .or (.nint (.var "n")) (.nint (.app2 .mul (.int 3) (.var "p"))),
    .or (.nint (.var "n")) (.nint (.app2 .mul (.int 4) (.var "p"))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200656
  description := "RUBI 1.1.2.7 #31"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:31" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#31"

/-- RUBI 1.1.2.7 #32 -/
def rule23 : CRule where
  id := "integration.rubi_1_1_2_7_r32"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "d") (.int (-1))))) (.app2 .add (.var "p") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))) (.app2 .add (.var "n") (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "x"))) (.var "p"))))]
  independent := ["c", "d", "n", "a", "b", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .or (.int (.var "n")) (.gt (.var "c") (.int 0)),
    .ge (.int 0) (.var "a"),
    .or (.nint (.var "n")) (.nint (.app2 .mul (.int 3) (.var "p"))),
    .or (.nint (.var "n")) (.nint (.app2 .mul (.int 4) (.var "p"))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200657
  description := "RUBI 1.1.2.7 #32"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:32" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#32"

/-- RUBI 1.1.2.7 #34 -/
def rule25 : CRule where
  id := "integration.rubi_1_1_2_7_r34"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.pow (.var "c") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "n")) (.pow (.var "c") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["c", "d", "n", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ge (.var "p") (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200659
  description := "RUBI 1.1.2.7 #34"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:34" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#34"

/-- RUBI 1.1.2.7 #35 -/
def rule26 : CRule where
  id := "integration.rubi_1_1_2_7_r35"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["c", "d", "n", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0)]
  priority := 200660
  description := "RUBI 1.1.2.7 #35"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:35" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#35"

/-- RUBI 1.1.2.7 #37 -/
def rule28 : CRule where
  id := "integration.rubi_1_1_2_7_r37"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["c", "d", "n", "a", "b"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1)]
  priority := 200662
  description := "RUBI 1.1.2.7 #37"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:37" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#37"

/-- RUBI 1.1.2.7 #42 -/
def rule33 : CRule where
  id := "integration.rubi_1_1_2_7_r42"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:42"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.var "c")) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int (-1)))))]
  substs := [("I1", (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200667
  description := "RUBI 1.1.2.7 #42"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:42" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#42"

/-- RUBI 1.1.2.7 #43 -/
def rule34 : CRule where
  id := "integration.rubi_1_1_2_7_r43"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:43"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.var "c")) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int (-1)))))]
  substs := [("I1", (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200668
  description := "RUBI 1.1.2.7 #43"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:43" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#43"

/-- RUBI 1.1.2.7 #44 -/
def rule35 : CRule where
  id := "integration.rubi_1_1_2_7_r44"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["c", "d", "n", "a", "b"]
  conditions := [.nint (.app2 .mul (.int 2) (.var "n"))]
  priority := 200669
  description := "RUBI 1.1.2.7 #44"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:44" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#44"

/-- RUBI 1.1.2.7 #45 -/
def rule36 : CRule where
  id := "integration.rubi_1_1_2_7_r45"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "p")) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["c", "d", "n", "a", "b", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200670
  description := "RUBI 1.1.2.7 #45"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:45" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#45"

/-- RUBI 1.1.2.7 #49 -/
def rule40 : CRule where
  id := "integration.rubi_1_1_2_7_r49"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "n")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["c", "d", "n", "a", "b", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200674
  description := "RUBI 1.1.2.7 #49"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:49" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#49"

/-- RUBI 1.1.2.7 #58 -/
def rule49 : CRule where
  id := "integration.rubi_1_1_2_7_r58"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:58"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.app2 .mul (.int (-1)) (.var "a")) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int (-1)) (.var "a")) (.pow (.int 4) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.pow (.app2 .add (.app2 .mul (.pow (.pow (.app2 .mul (.int (-1)) (.var "a")) (.pow (.int 4) (.int (-1)))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.app2 .mul (.int (-1)) (.var "a")) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int (-1)) (.var "a")) (.pow (.int 4) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.pow (.app2 .add (.app2 .mul (.pow (.pow (.app2 .mul (.int (-1)) (.var "a")) (.pow (.int 4) (.int (-1)))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int (-1)))))))
  independent := ["c", "d", "a", "b"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.int 0) (.var "a"),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200683
  description := "RUBI 1.1.2.7 #58"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:58" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#58"

/-- RUBI 1.1.2.7 #59 -/
def rule51 : CRule where
  id := "integration.rubi_1_1_2_7_r59"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:59"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200684
  description := "RUBI 1.1.2.7 #59"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:59" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#59"

/-- RUBI 1.1.2.7 #60 -/
def rule52 : CRule where
  id := "integration.rubi_1_1_2_7_r60"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:60"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2))) (.var "b")) (.var "d")) (.app1 .arctan (.app2 .add (.app2 .mul (.int 1) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 6) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.pow (.var "c") (.int 2)) (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))))) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 6) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.pow (.var "c") (.int 2)) (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d")) (.app1 .ln (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.pow (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 6) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.pow (.var "c") (.int 2)) (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.var "b")) (.var "d")) (.app1 .ln (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 6) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.pow (.var "c") (.int 2)) (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.pow (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 6) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.pow (.var "c") (.int 2)) (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1)))))
  independent := ["c", "d", "a", "b"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "a")) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200685
  description := "RUBI 1.1.2.7 #60"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:60" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#60"

/-- RUBI 1.2.1.2 #123 -/
def rule53 : CRule where
  id := "integration.rubi_1_2_1_2_r123"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:123"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "e")) (.var "x")) (.pow (.var "d") (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.var "e")) (.var "x")) (.pow (.var "d") (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1)))))]
  independent := ["d", "e", "a", "c"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int 9) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 200686
  description := "RUBI 1.2.1.2 #123"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:123" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#123"

/-- RUBI 1.2.1.2 #124 -/
def rule54 : CRule where
  id := "integration.rubi_1_2_1_2_r124"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:124"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1)))))]
  independent := ["d", "e", "a", "c"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int 9) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .ge (.int 0) (.var "a"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 200687
  description := "RUBI 1.2.1.2 #124"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:124" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#124"

/-- RUBI 1.1.2.7 #64 -/
def rule56 : CRule where
  id := "integration.rubi_1_1_2_7_r64"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")) (.pow (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))) (.app2 .mul (.int (-1)) (.var "n")))))]
  independent := ["c", "d", "n", "a", "b", "p"]
  conditions := [.int (.var "n"),
    .gt (.int (-1)) (.var "n"),
    .gt (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200689
  description := "RUBI 1.1.2.7 #64"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:64" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#64"

/-- RUBI 1.1.2.7 #65 -/
def rule57 : CRule where
  id := "integration.rubi_1_1_2_7_r65"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:65"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.app2 .mul (.int 2) (.var "p")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2))))) (.var "x"))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2))))) (.var "x"))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["c", "d", "n", "a", "b", "p"]
  conditions := [.int (.var "n"),
    .gt (.int (-1)) (.var "n"),
    .gt (.int 0) (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200690
  description := "RUBI 1.1.2.7 #65"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:65" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#65"

/-- RUBI 1.1.2.7 #66 -/
def rule58 : CRule where
  id := "integration.rubi_1_1_2_7_r66"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:66"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.pow (.var "d") (.int 2)) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 4))) (.pow (.pow (.var "d") (.int 2)) (.int (-1))))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))]
  independent := ["c", "d", "a", "b"]
  conditions := [.gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200691
  description := "RUBI 1.1.2.7 #66"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:66" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#66"

/-- RUBI 1.1.2.7 #67 -/
def rule59 : CRule where
  id := "integration.rubi_1_1_2_7_r67"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:67"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)))) (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)))) (.int (-1))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2))) (.var "x"))) (.pow (.int 2) (.int (-1)))) (.int 2)))]
  independent := ["c", "d", "a", "b"]
  conditions := [.gt (.int 0) (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))),
    .gt (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200692
  description := "RUBI 1.1.2.7 #67"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:67" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#67"

/-- RUBI 1.1.2.7 #68 -/
def rule60 : CRule where
  id := "integration.rubi_1_1_2_7_r68"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:68"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.int 2)) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.gt (.int 0) (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))),
    .ge (.int 0) (.var "a"),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200693
  description := "RUBI 1.1.2.7 #68"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:68" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#68"

/-- RUBI 1.1.2.7 #69 -/
def rule61 : CRule where
  id := "integration.rubi_1_1_2_7_r69"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:69"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.pow (.var "d") (.int 2)) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 4))) (.pow (.pow (.var "d") (.int 2)) (.int (-1))))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))]
  independent := ["c", "d", "a", "b"]
  conditions := [.gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200694
  description := "RUBI 1.1.2.7 #69"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:69" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#69"

/-- RUBI 1.1.2.7 #70 -/
def rule62 : CRule where
  id := "integration.rubi_1_1_2_7_r70"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:70"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)))) (.int (-1))))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2))) (.var "x"))) (.pow (.int 2) (.int (-1)))) (.int 2)))]
  independent := ["c", "d", "a", "b"]
  conditions := [.gt (.int 0) (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))),
    .gt (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200695
  description := "RUBI 1.1.2.7 #70"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:70" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#70"

/-- RUBI 1.1.2.7 #71 -/
def rule63 : CRule where
  id := "integration.rubi_1_1_2_7_r71"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:71"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.int 2))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.gt (.int 0) (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))),
    .ge (.int 0) (.var "a"),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200696
  description := "RUBI 1.1.2.7 #71"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:71" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#71"

/-- RUBI 1.1.2.7 #72 -/
def rule64 : CRule where
  id := "integration.rubi_1_1_2_7_r72"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:72"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.pow (.var "a") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x"))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2))) (.var "x"))) (.var "p"))))]
  independent := ["c", "d", "n", "a", "b", "p"]
  conditions := [.gt (.var "a") (.int 0),
    .gt (.int 0) (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200697
  description := "RUBI 1.1.2.7 #72"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:72" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#72"

/-- RUBI 1.1.2.7 #73 -/
def rule66 : CRule where
  id := "integration.rubi_1_1_2_7_r73"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:73"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)))) (.int (-1))))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)))) (.int (-1))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)))) (.int (-1))))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)))) (.int (-1))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["c", "d", "n", "a", "b", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200698
  description := "RUBI 1.1.2.7 #73"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:73" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#73"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.2.7 #74 -/
def rule67 : CRule where
  id := "integration.rubi_1_1_2_7_r74"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:74"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["c", "d", "u0", "u1", "n", "a", "b", "p"]
  conditions := [.or (.ne (.var "u0") (.int 0)) (.ne (.var "u1") (.int 1)),
    .ne (.var "u1") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200699
  description := "RUBI 1.1.2.7 #74"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:74" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#74"

end

end OSR.Rubi.S1_1_2_7
