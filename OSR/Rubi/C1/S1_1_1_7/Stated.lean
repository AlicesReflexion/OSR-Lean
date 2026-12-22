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

/-! # Rubi section 1.1.1.7: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_7

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule1 : CRule where
  id := "integration.release4173_1_1_1_7_r1"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:1"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "B")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (3)) (.var "d")) (.var "f")) (.var "h")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (3)) (.var "d")) (.var "f")) (.var "h")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (3)) (.var "a")) (.var "A")) (.var "d")) (.var "f")) (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h"))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (3)) (.var "A")) (.var "b")) (.var "d")) (.var "f")) (.var "h")) (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (3)) (.var "a")) (.var "d")) (.var "f")) (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h"))))))) (.var "x")))))]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  independent := ["A", "B", "a", "b", "c", "d", "e", "f", "g", "h"]
  priority := 2138
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#1", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule3 : CRule where
  id := "integration.release4173_1_1_1_7_r3"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:3"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (2))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (2)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "f")) (.var "h")) (.int (-1)))) (.var "I1")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.var "f")) (.var "h")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int (3)) (.pow (.int (2)) (.int (-1))))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "A")) (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))))) (.int (0)),
    .ne (.var "b") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  independent := ["A", "B", "a", "b", "c", "d", "e", "f", "g", "h"]
  priority := 2139
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#3", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule6 : CRule where
  id := "integration.release4173_1_1_1_7_r6"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:6"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "B")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "c")) (.var "e")) (.var "g")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int (2))) (.var "A")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "A")) (.var "b")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h")))) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2)))) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1))))))) (.var "x"))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (4)) (.var "m")) (.app2 .mul (.int (-1)) (.int (1))))))))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.int (.app2 .mul (.int (2)) (.var "m")), .gt (.var "m") (.int (1)),
    .ne (.var "b") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  independent := ["A", "B", "a", "b", "c", "d", "e", "f", "g", "h", "m"]
  priority := 200370
  description := "Rubi 4.17.3.0 1.1.1.7 #6"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#6", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule10 : CRule where
  id := "integration.release4173_1_1_1_7_r10"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:10"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.var "x") (.int (2)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "C")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (3)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (3)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (3)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "c")) (.var "e")) (.var "g")) (.var "m"))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (3)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h"))))))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "h")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.int (.app2 .mul (.int (2)) (.var "m")), .gt (.var "m") (.int (0)),
    .ne (.var "b") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  independent := ["A", "C", "a", "b", "c", "d", "e", "f", "g", "h", "m"]
  priority := 2145
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#10", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.1.7 #9 -/
def rule3_listRule9 : CRule where
  id := "integration.rubi_1_1_1_7_r9"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "h")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "f")) (.var "h")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "A", "B"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := 11928
  description := "RUBI 1.1.1.7 #9"
  provenance := Toolkit.Statements.Helpers.integrationRec164_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:9" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#9"

/-- RUBI 1.1.1.7 #12 -/
def rule7 : CRule where
  id := "integration.rubi_1_1_1_7_r12"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "A", "B"]
  conditions := [.ne (.var "B") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := 11933
  description := "RUBI 1.1.1.7 #12"
  provenance := Toolkit.Statements.Helpers.integrationRec164_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:12" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#12"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.1.7 #10 -/
def rule5 : CRule where
  id := "integration.rubi_1_1_1_7_r10"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "f")) (.var "h")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "f")) (.var "h")) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "b")) (.var "d")) (.var "f")) (.var "h")) (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h"))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "f")) (.var "h")) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))),
    ("I3", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := 11948
  description := "RUBI 1.1.1.7 #10"
  provenance := Toolkit.Statements.Helpers.integrationRec166_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:10" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#10"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.1.7 #16 -/
def rule11 : CRule where
  id := "integration.rubi_1_1_1_7_r16"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "C") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "h")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "f")) (.var "h")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "f")) (.var "h")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "b")) (.var "d")) (.var "f")) (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "f")) (.var "h"))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "B")) (.var "d")) (.var "f")) (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "h")) (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h"))))))) (.var "x")))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "A", "B", "C"]
  conditions := [.ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := 12122
  description := "RUBI 1.1.1.7 #16"
  provenance := Toolkit.Statements.Helpers.integrationRec170_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:16" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#16"

/-- RUBI 1.1.1.7 #17 -/
def rule12 : CRule where
  id := "integration.rubi_1_1_1_7_r17"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "C") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "h")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "f")) (.var "h")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "f")) (.var "h")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "b")) (.var "d")) (.var "f")) (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "f")) (.var "h"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "h")) (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))))) (.var "x")))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "A", "C"]
  conditions := [.ne (.var "C") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := 12139
  description := "RUBI 1.1.1.7 #17"
  provenance := Toolkit.Statements.Helpers.integrationRec170_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:17" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#17"

/-- RUBI 1.1.1.7 #14 -/
def rule9 : CRule where
  id := "integration.rubi_1_1_1_7_r14"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "C")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "e")) (.var "g")) (.var "m"))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.var "a") (.var "B"))) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h"))))))) (.var "x"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.app2 .mul (.app2 .mul (.int 2) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "h")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h"))))))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "A", "B", "C", "m"]
  conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .gt (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := 12158
  description := "RUBI 1.1.1.7 #14"
  provenance := Toolkit.Statements.Helpers.integrationRec170_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:14" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#14"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.1.7 #13 -/
def rule8 : CRule where
  id := "integration.rubi_1_1_1_7_r13"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "a") (.int 2))) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h"))))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "e")) (.var "g")) (.app2 .add (.var "m") (.int 1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "m") (.int 2))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 5))) (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B")))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "m", "A", "B", "c", "d", "e", "f", "g", "h"]
  conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "b") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := 200372
  description := "RUBI 1.1.1.7 #13"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:13" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#13"

/-- RUBI 1.1.1.7 #18 -/
def rule13 : CRule where
  id := "integration.rubi_1_1_1_7_r18"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "a") (.int 2))) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h"))))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C")))) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "e")) (.var "g")) (.app2 .add (.var "m") (.int 1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "m") (.int 2))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "c")) (.var "e")) (.var "g")) (.app2 .add (.var "m") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h")))))))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 5))) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C")))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "m", "A", "B", "C", "c", "d", "e", "f", "g", "h"]
  conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "b") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := 200377
  description := "RUBI 1.1.1.7 #18"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:18" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#18"

/-- RUBI 1.1.1.7 #19 -/
def rule14 : CRule where
  id := "integration.rubi_1_1_1_7_r19"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "a") (.int 2))) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h"))))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h")))))) (.app2 .mul (.app2 .mul (.var "a") (.var "C")) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "e")) (.var "g")) (.app2 .add (.var "m") (.int 1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "m") (.int 2))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "c")) (.var "e")) (.var "g")) (.app2 .add (.var "m") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h")))))))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 5))) (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C")))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "m", "A", "C", "c", "d", "e", "f", "g", "h"]
  conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "b") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := 200378
  description := "RUBI 1.1.1.7 #19"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:19" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#19"

/-- RUBI 1.1.1.7 #3 -/
def listRule3 : CRule where
  id := "integration.rubi_1_1_1_7_r3"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.var "x") (.var "m"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "p"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "q")))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p")))))) (.var "n"))))]
  independent := ["u", "m", "a", "p", "b", "q", "n"]
  conditions := [.int (.var "n"),
    .gt (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p"))) (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 200382
  description := "RUBI 1.1.1.7 #3"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:3" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#3"

/-- RUBI 1.1.1.7 #4 -/
def listRule4 : CRule where
  id := "integration.rubi_1_1_1_7_r4"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.var "x") (.var "m"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "p"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "q")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "r")))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.var "p")))))) (.var "n"))))]
  independent := ["u", "m", "a", "p", "b", "q", "c", "r", "n"]
  conditions := [.int (.var "n"),
    .gt (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p"))) (.int 0),
    .gt (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.var "p"))) (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 200383
  description := "RUBI 1.1.1.7 #4"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:4" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#4"

/-- RUBI 1.1.1.7 #7 -/
def listRule7 : CRule where
  id := "integration.rubi_1_1_1_7_r7"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "p"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "q")))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.var "x") (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p")))))) (.var "n"))))]
  independent := ["u", "a", "p", "b", "q", "n"]
  conditions := [.int (.var "n"),
    .gt (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p"))) (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 200384
  description := "RUBI 1.1.1.7 #7"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:7" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#7"

/-- RUBI 1.1.1.7 #8 -/
def listRule8 : CRule where
  id := "integration.rubi_1_1_1_7_r8"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "p"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "q")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "r")))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.var "x") (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.var "p")))))) (.var "n"))))]
  independent := ["u", "a", "p", "b", "q", "c", "r", "n"]
  conditions := [.int (.var "n"),
    .gt (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p"))) (.int 0),
    .gt (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.var "p"))) (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 200385
  description := "RUBI 1.1.1.7 #8"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:8" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#8"

/-- RUBI 1.1.1.7 #11 -/
def listRule11 : CRule where
  id := "integration.rubi_1_1_1_7_r11"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.var "a") (.var "B"))) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "m", "A", "B", "c", "d", "e", "f", "g", "h"]
  conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .gt (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := 200386
  description := "RUBI 1.1.1.7 #11"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:11" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#11"

end

end OSR.Rubi.S1_1_1_7
