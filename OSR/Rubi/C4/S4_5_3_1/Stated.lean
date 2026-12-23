module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.Statements
public import OSR.HeadSemantics

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.3.1: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_3_1

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule14 : CRule where
  id := "integration.release4173_4_5_3_1_r14"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m:14"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "b")) (.app2 .add (.var "m") (.int (2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.var "m") (.int (1)))))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  independent := ["A", "B", "a", "b", "e", "f", "m"]
  priority := 4587
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#14", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule22 : CRule where
  id := "integration.release4173_4_5_3_1_r22"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m:22"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.var "n"))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.var "m") (.app2 .mul (.int (1)) (.pow (.int (2)) (.int (-1)))), .gt (.int (-1)) (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  independent := ["A", "B", "a", "b", "d", "e", "f", "m", "n"]
  priority := 4595
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#22", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule27 : CRule where
  id := "integration.release4173_4_5_3_1_r27"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m:27"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (0)) (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  independent := ["A", "B", "a", "b", "d", "e", "f", "m", "n"]
  priority := 4600
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#27", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule34 : CRule where
  id := "integration.release4173_4_5_3_1_r34"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m:34"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "d") (.int (2)))) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2)))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .add (.var "m") (.int (1)))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "b")) (.var "d")) (.app2 .add (.var "m") (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "B")) (.app2 .add (.app2 .mul (.pow (.var "a") (.int (2))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.var "m") (.int (1)))))))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2)))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .gt (.var "n") (.int (1)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  independent := ["A", "B", "a", "b", "d", "e", "f", "m", "n"]
  priority := 4607
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#34", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule43 : CRule where
  id := "integration.release4173_4_5_3_1_r43"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m:43"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))), ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int (0)), .ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["A", "B", "a", "b", "d", "e", "f", "n"]
  priority := 4616
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#43", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.5.3.1 #7 -/
def rule7 : CRule where
  id := "integration.rubi_4_5_3_1_r7"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "m")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "m") (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "m")) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.int 1)))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "A", "B", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 13352
  description := "RUBI 4.5.3.1 #7"
  provenance := Toolkit.Statements.Helpers.integrationRec176_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):7" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#7"

/-- RUBI 4.5.3.1 #14 -/
def rule14_listRule14 : CRule where
  id := "integration.rubi_4_5_3_1_r14"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "b")) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.int 1))))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "A", "B", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 13353
  description := "RUBI 4.5.3.1 #14"
  provenance := Toolkit.Statements.Helpers.integrationRec176_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):14" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#14"

/-- RUBI 4.5.3.1 #33 -/
def rule33 : CRule where
  id := "integration.rubi_4_5_3_1_r33"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 3)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.int 1))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "e", "f", "A", "B", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 13355
  description := "RUBI 4.5.3.1 #33"
  provenance := Toolkit.Statements.Helpers.integrationRec176_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):33" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#33"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.5.3.1 #8 -/
def rule8 : CRule where
  id := "integration.rubi_4_5_3_1_r8"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .add (.var "m") (.int 2))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "A", "B", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 13507
  description := "RUBI 4.5.3.1 #8"
  provenance := Toolkit.Statements.Helpers.integrationRec177_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):8" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#8"

/-- RUBI 4.5.3.1 #26 -/
def rule26 : CRule where
  id := "integration.rubi_4_5_3_1_r26"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.var "n"))) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "m"))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "n") (.int 1),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 13509
  description := "RUBI 4.5.3.1 #26"
  provenance := Toolkit.Statements.Helpers.integrationRec177_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):26" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#26"

/-- RUBI 4.5.3.1 #34 -/
def rule34_listRule34 : CRule where
  id := "integration.rubi_4_5_3_1_r34"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .add (.var "m") (.int 1))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "b")) (.var "d")) (.app2 .add (.var "m") (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "B")) (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.int 1))))))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .gt (.var "n") (.int 1),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 13510
  description := "RUBI 4.5.3.1 #34"
  provenance := Toolkit.Statements.Helpers.integrationRec177_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):34" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#34"

/-- RUBI 4.5.3.1 #43 -/
def rule43_listRule43 : CRule where
  id := "integration.rubi_4_5_3_1_r43"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 13511
  description := "RUBI 4.5.3.1 #43"
  provenance := Toolkit.Statements.Helpers.integrationRec177_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):43" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#43"

/-- RUBI 4.5.3.1 #22 -/
def rule22_listRule22 : CRule where
  id := "integration.rubi_4_5_3_1_r22"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.var "n"))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))),
    .gt (.int (-1)) (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 13560
  description := "RUBI 4.5.3.1 #22"
  provenance := Toolkit.Statements.Helpers.integrationRec177_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):22" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#22"

/-- RUBI 4.5.3.1 #32 -/
def rule32 : CRule where
  id := "integration.rubi_4_5_3_1_r32"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")))) (.app2 .add (.var "m") (.int 1))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "e", "f", "m", "d", "n", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .gt (.var "n") (.int 0),
    .gt (.int 1) (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205249
  description := "RUBI 4.5.3.1 #32"
  provenance := OSR.Rubi.Stated.Common.migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):32" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#32"

/-- An earlier transcription of RUBI 4.5.3.1 #32 that lacks a condition or has another form of one; `rule32`
is the exported rule. -/
def rule32_superseded : CRule where
  id := "integration.rubi_4_5_3_1_r32"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")))) (.app2 .add (.var "m") (.int 1))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .gt (.var "n") (.int 0)]
  priority := 13561
  description := "RUBI 4.5.3.1 #32"
  provenance := Toolkit.Statements.Helpers.integrationRec177_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):32" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#32"

/-- RUBI 4.5.3.1 #41 -/
def rule41 : CRule where
  id := "integration.rubi_4_5_3_1_r41"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "A") (.var "I1")) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 13562
  description := "RUBI 4.5.3.1 #41"
  provenance := Toolkit.Statements.Helpers.integrationRec177_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):41" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#41"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.5.3.1 #3 -/
def rule3 : CRule where
  id := "integration.rubi_4_5_3_1_r3"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
    ("I2", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 13700
  description := "RUBI 4.5.3.1 #3"
  provenance := Toolkit.Statements.Helpers.integrationRec178_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):3" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#3"

/-- RUBI 4.5.3.1 #27 -/
def rule27_listRule27 : CRule where
  id := "integration.rubi_4_5_3_1_r27"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int 0) (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 13702
  description := "RUBI 4.5.3.1 #27"
  provenance := Toolkit.Statements.Helpers.integrationRec178_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):27" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#27"

/-- RUBI 4.5.3.1 #36 -/
def rule36 : CRule where
  id := "integration.rubi_4_5_3_1_r36"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.var "m") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "m") (.var "n")))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "m")) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.var "n")))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "e", "f", "m", "d", "n", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.int 1) (.var "m"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205253
  description := "RUBI 4.5.3.1 #36"
  provenance := OSR.Rubi.Stated.Common.migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):36" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#36"

/-- An earlier transcription of RUBI 4.5.3.1 #36 that lacks a condition or has another form of one; `rule36`
is the exported rule. -/
def rule36_superseded : CRule where
  id := "integration.rubi_4_5_3_1_r36"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.var "m") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "m") (.var "n")))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "m")) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.var "n")))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.var "n") (.int 0)]
  priority := 13703
  description := "RUBI 4.5.3.1 #36"
  provenance := Toolkit.Statements.Helpers.integrationRec178_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):36" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#36"

/-- RUBI 4.5.3.1 #45 -/
def rule46 : CRule where
  id := "integration.rubi_4_5_3_1_r45"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "m")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .mul (.int 2) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))) (.pow (.app2 .add (.var "B") (.app2 .mul (.var "A") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "p"))) (.pow (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "n", "p", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .int (.var "n"),
    .int (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 13704
  description := "RUBI 4.5.3.1 #45"
  provenance := Toolkit.Statements.Helpers.integrationRec178_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):45" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#45"

/-- RUBI 4.5.3.1 #4 -/
def rule4 : CRule where
  id := "integration.rubi_4_5_3_1_r4"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "A", "B", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "m")) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.int 1)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 13753
  description := "RUBI 4.5.3.1 #4"
  provenance := Toolkit.Statements.Helpers.integrationRec178_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):4" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#4"

/-- RUBI 4.5.3.1 #12 -/
def rule12 : CRule where
  id := "integration.rubi_4_5_3_1_r12"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))),
    ("I2", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))))]
  independent := ["a", "b", "A", "B", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 13754
  description := "RUBI 4.5.3.1 #12"
  provenance := Toolkit.Statements.Helpers.integrationRec178_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):12" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#12"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.5.3.1 #10 -/
def rule10 : CRule where
  id := "integration.rubi_4_5_3_1_r10"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.int (-1)) (.var "B"))) (.var "I1")) (.app2 .mul (.var "B") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "A", "B"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "A") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "B") (.int 2)))) (.int 0)]
  priority := 16010
  description := "RUBI 4.5.3.1 #10"
  provenance := Toolkit.Statements.Helpers.integrationRec185_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):10" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#10"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.5.3.1 #15 -/
def rule15 : CRule where
  id := "integration.rubi_4_5_3_1_r15"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "A", "B", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ge (.var "m") (.int (-1)),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 17804
  description := "RUBI 4.5.3.1 #15"
  provenance := Toolkit.Statements.Helpers.integrationRec190_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):15" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#15"

/-- RUBI 4.5.3.1 #29 -/
def rule29 : CRule where
  id := "integration.rubi_4_5_3_1_r29"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "A")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "b")) (.app2 .mul (.var "a") (.var "B")))) (.var "n")) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "B")) (.var "n")) (.app2 .mul (.var "A") (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "n")) (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.int 1)))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "B")) (.var "n")) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ge (.int (-1)) (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 17805
  description := "RUBI 4.5.3.1 #29"
  provenance := Toolkit.Statements.Helpers.integrationRec190_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):29" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#29"

/-- RUBI 4.5.3.1 #30 -/
def rule30 : CRule where
  id := "integration.rubi_4_5_3_1_r30"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "b")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 1)))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "B")) (.var "n")) (.app2 .mul (.var "A") (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "n")) (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.int 1) (.var "n")))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "m") (.var "n"))))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1),
    .ge (.int (-1)) (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 17827
  description := "RUBI 4.5.3.1 #30"
  provenance := Toolkit.Statements.Helpers.integrationRec190_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):30" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#30"

/-- RUBI 4.5.3.1 #6 -/
def rule6 : CRule where
  id := "integration.rubi_4_5_3_1_r6"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "m")) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))))]
  independent := ["a", "b", "A", "B", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "m")) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.int 1)))) (.int 0),
    .ge (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 17844
  description := "RUBI 4.5.3.1 #6"
  provenance := Toolkit.Statements.Helpers.integrationRec190_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):6" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#6"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.5.3.1 #37 -/
def rule37 : CRule where
  id := "integration.rubi_4_5_3_1_r37"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "e", "f", "m", "d", "n", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.int 1) (.var "m"),
    .ge (.int (-1)) (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205254
  description := "RUBI 4.5.3.1 #37"
  provenance := OSR.Rubi.Stated.Common.migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):37" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#37"

/-- An earlier transcription of RUBI 4.5.3.1 #37 that lacks a condition or has another form of one; `rule37`
is the exported rule. -/
def rule37_superseded : CRule where
  id := "integration.rubi_4_5_3_1_r37"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .ge (.int (-1)) (.var "n")]
  priority := 18015
  description := "RUBI 4.5.3.1 #37"
  provenance := Toolkit.Statements.Helpers.integrationRec191_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):37" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#37"

/-- RUBI 4.5.3.1 #1 -/
def rule1 : CRule where
  id := "integration.rubi_4_5_3_1_r1"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "a")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.var "B") (.var "a")) (.app2 .mul (.var "A") (.var "b")))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.var "b")) (.var "n")) (.app2 .mul (.app2 .mul (.var "A") (.var "a")) (.app2 .add (.var "n") (.int 1)))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ge (.int (-1)) (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 18032
  description := "RUBI 4.5.3.1 #1"
  provenance := Toolkit.Statements.Helpers.integrationRec191_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):1" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#1"

/-- RUBI 4.5.3.1 #23 -/
def rule23 : CRule where
  id := "integration.rubi_4_5_3_1_r23"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "d")) (.app2 .add (.var "m") (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.var "b")) (.var "d")) (.var "n"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "d")) (.app2 .add (.var "m") (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "n", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))),
    .ge (.var "n") (.int (-1)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 18033
  description := "RUBI 4.5.3.1 #23"
  provenance := Toolkit.Statements.Helpers.integrationRec191_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):23" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#23"

/-- RUBI 4.5.3.1 #39 -/
def rule39 : CRule where
  id := "integration.rubi_4_5_3_1_r39"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "a")) (.app2 .add (.var "n") (.int 1))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ge (.int (-1)) (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 18034
  description := "RUBI 4.5.3.1 #39"
  provenance := Toolkit.Statements.Helpers.integrationRec191_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):39" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#39"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.5.3.1 #2 -/
def rule2 : CRule where
  id := "integration.rubi_4_5_3_1_r2"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "n") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "a")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "B") (.var "b")) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.var "B") (.var "a"))) (.app2 .add (.var "n") (.int 1))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .gt (.var "n") (.int (-1)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 18648
  description := "RUBI 4.5.3.1 #2"
  provenance := Toolkit.Statements.Helpers.integrationRec193_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):2" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#2"

/-- RUBI 4.5.3.1 #18 -/
def rule18 : CRule where
  id := "integration.rubi_4_5_3_1_r18"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.var "n")))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .gt (.var "m") (.int (-1)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 18663
  description := "RUBI 4.5.3.1 #18"
  provenance := Toolkit.Statements.Helpers.integrationRec193_migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):18" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#18"

end

section
open Calculus

/-- RUBI 4.5.3.1, Toolkit.Statements.Helpers.integrationRecovered_source rule 40 (OSR legacy ID). -/
def rule40_source : CRule where
  id := "integration.source_4_5_3_1_r40"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):40"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "A") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "B") (.app1 .csc (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_root
    (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "d") (.app1 .csc (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x"))))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b")
    (.app1 .csc (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))) (Toolkit.Statements.Helpers.integrationRecovered_z 2))) (Toolkit.Statements.Helpers.integrationRecovered_z (-1))))
  result := (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "A") (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))) (Toolkit.Statements.Helpers.integrationRecovered_v "osrIntegral1")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_add
    (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "A") (Toolkit.Statements.Helpers.integrationRecovered_v "b")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "a")) (Toolkit.Statements.Helpers.integrationRecovered_v "B")))) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_v "d")) (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))) (Toolkit.Statements.Helpers.integrationRecovered_v
    "osrIntegral2")))
  integrals := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (.app1 .csc (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v
    "x")))))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "d") (.app1 .csc (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x"))))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_z
    (-1))))), ("osrIntegral2", (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "d") (.app1 .csc (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x"))))) (Toolkit.Statements.Helpers.integrationRecovered_z
    2)) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (.app1 .csc (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_z
    (-1)))))]
  independent := ["A", "B", "a", "b", "d", "e", "f"]
  conditions := [(.ne (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "A") (Toolkit.Statements.Helpers.integrationRecovered_v "b")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "a")) (Toolkit.Statements.Helpers.integrationRecovered_v "B"))) (Toolkit.Statements.Helpers.integrationRecovered_z 0)), (.ne (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_pow
    (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_z 2)))) (Toolkit.Statements.Helpers.integrationRecovered_z 0)),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 104504
  description := "RUBI 4.5.3.1, source rule 40 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):40"
    "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#40" "4.16.1"

/-- RUBI 4.5.3.1, Toolkit.Statements.Helpers.integrationRecovered_source rule 42 (OSR legacy ID). -/
def rule42_source : CRule where
  id := "integration.source_4_5_3_1_r42"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):42"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (.app1 .csc (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x")))))) (Toolkit.Statements.Helpers.integrationRecovered_z 2))
    (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "A") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "B") (.app1 .csc (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x"))))))) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "d")
    (.app1 .csc (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x"))))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_z (-1))))
  result := (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "B") (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_v "d") (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))) (Toolkit.Statements.Helpers.integrationRecovered_v "osrIntegral1")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "A") (Toolkit.Statements.Helpers.integrationRecovered_v
    "osrIntegral2")))
  integrals := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (.app1 .csc (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v
    "x")))))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "d") (.app1 .csc (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x"))))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)))),
    ("osrIntegral2", (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (.app1 .csc (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x"))))))
    (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "d") (.app1 .csc (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x"))))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))))]
  independent := ["A", "B", "a", "b", "d", "e", "f"]
  conditions := [(.ne (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "A") (Toolkit.Statements.Helpers.integrationRecovered_v "b")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "a")) (Toolkit.Statements.Helpers.integrationRecovered_v "B"))) (Toolkit.Statements.Helpers.integrationRecovered_z 0)), (.ne (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_pow
    (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_z 2)))) (Toolkit.Statements.Helpers.integrationRecovered_z 0))]
  priority := 104506
  description := "RUBI 4.5.3.1, source rule 42 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):42"
    "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#42" "4.16.1"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.3.1 #5 -/
def rule5 : CRule where
  id := "integration.rubi_4_5_3_1_r5"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "m")) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))))]
  independent := ["e", "f", "a", "b", "m", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "m")) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.int 1)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205222
  description := "RUBI 4.5.3.1 #5"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):5" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#5"

/-- RUBI 4.5.3.1 #13 -/
def rule13 : CRule where
  id := "integration.rubi_4_5_3_1_r13"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")) (.var "m"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["e", "f", "a", "b", "m", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205230
  description := "RUBI 4.5.3.1 #13"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):13" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#13"

/-- RUBI 4.5.3.1 #16 -/
def rule16 : CRule where
  id := "integration.rubi_4_5_3_1_r16"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1))))
  independent := ["a", "b", "e", "f", "m", "d", "n", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.var "n"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205233
  description := "RUBI 4.5.3.1 #16"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):16" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#16"

/-- RUBI 4.5.3.1 #17 -/
def rule17 : CRule where
  id := "integration.rubi_4_5_3_1_r17"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  independent := ["a", "b", "e", "f", "m", "d", "n", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .ge (.int (-1)) (.var "m"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205234
  description := "RUBI 4.5.3.1 #17"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):17" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#17"

/-- RUBI 4.5.3.1 #19 -/
def rule19 : CRule where
  id := "integration.rubi_4_5_3_1_r19"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):19"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "B")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1))))
  independent := ["a", "b", "e", "f", "d", "n", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "B")) (.var "n"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205236
  description := "RUBI 4.5.3.1 #19"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):19" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#19"

/-- RUBI 4.5.3.1 #20 -/
def rule20 : CRule where
  id := "integration.rubi_4_5_3_1_r20"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "n")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "B")) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")) (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "e", "f", "d", "n", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "B")) (.var "n"))) (.int 0),
    .gt (.int 0) (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  priority := 205237
  description := "RUBI 4.5.3.1 #20"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):20" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#20"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := []

/-- RUBI 4.5.3.1 #21 -/
def rule21 : CRule where
  id := "integration.rubi_4_5_3_1_r21"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "B")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "B")) (.var "n"))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  independent := ["a", "b", "e", "f", "d", "n", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "B")) (.var "n"))) (.int 0),
    .ge (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205238
  description := "RUBI 4.5.3.1 #21"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):21" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#21"

/-- RUBI 4.5.3.1 #24 -/
def rule24 : CRule where
  id := "integration.rubi_4_5_3_1_r24"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "a")) (.var "d")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "b")) (.var "d")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.var "n"))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "m", "d", "n", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205241
  description := "RUBI 4.5.3.1 #24"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):24" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#24"

/-- RUBI 4.5.3.1 #25 -/
def rule25 : CRule where
  id := "integration.rubi_4_5_3_1_r25"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "A")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "m", "d", "n", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m"),
    .ge (.int 0) (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205242
  description := "RUBI 4.5.3.1 #25"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):25" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#25"

/-- RUBI 4.5.3.1 #28 -/
def rule28 : CRule where
  id := "integration.rubi_4_5_3_1_r28"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  independent := ["a", "b", "e", "f", "m", "d", "n", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 205245
  description := "RUBI 4.5.3.1 #28"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):28" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#28"

/-- RUBI 4.5.3.1 #31 -/
def rule31 : CRule where
  id := "integration.rubi_4_5_3_1_r31"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "A")) (.app2 .add (.var "m") (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "B")) (.var "n"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "b")) (.app2 .mul (.var "a") (.var "B")))) (.app2 .add (.var "m") (.var "n"))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "B")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.var "n"))) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "e", "f", "m", "d", "n", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1),
    .or (.or (.nint (.var "n")) (.ge (.int 1) (.var "n"))) (.int (.var "m")),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205248
  description := "RUBI 4.5.3.1 #31"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):31" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#31"

/-- RUBI 4.5.3.1 #35 -/
def rule35 : CRule where
  id := "integration.rubi_4_5_3_1_r35"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "B")) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .add (.var "m") (.int 1))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "e", "f", "m", "d", "n", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .or (.or (.or (.nint (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0))) (.nint (.var "n"))) (.ge (.var "n") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205252
  description := "RUBI 4.5.3.1 #35"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):35" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#35"

/-- RUBI 4.5.3.1 #38 -/
def rule38 : CRule where
  id := "integration.rubi_4_5_3_1_r38"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.pow (.var "d") (.int 2))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "e", "f", "m", "d", "n", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "n") (.int 1),
    .ne (.app2 .add (.var "m") (.var "n")) (.int 0),
    .or (.nint (.var "m")) (.ge (.int 1) (.var "m")),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205255
  description := "RUBI 4.5.3.1 #38"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):38" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#38"

/-- RUBI 4.5.3.1 #44 -/
def rule44 : CRule where
  id := "integration.rubi_4_5_3_1_r44"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "m", "d", "n", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 205261
  description := "RUBI 4.5.3.1 #44"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):44" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#44"

end

end OSR.Rubi.S4_5_3_1
