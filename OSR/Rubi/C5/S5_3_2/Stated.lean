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

/-! # Rubi section 5.3.2: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_3_2

section
open OSR OSR.Calculus

abbrev atan := Expr.app1 .arctan

/-- Rubi 5.3.2, release cell 7. -/
def rule7 : CRule where
  id := "integration.release4173_5_3_2_r7"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m:7"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp45HyperRules_mul (Toolkit.Statements.lp45HyperRules_pow (.var "x") (.var "m")) (Toolkit.Statements.lp45HyperRules_pow (Toolkit.Statements.lp45HyperRules_add (.var "a") (Toolkit.Statements.lp45HyperRules_mul (.var "b") (atan (Toolkit.Statements.lp45HyperRules_mul (.var "c") (Toolkit.Statements.lp45HyperRules_pow (.var "x") (.var "n")))))) (.var "p")))
  result := (Toolkit.Statements.lp45HyperRules_add (Toolkit.Statements.lp45HyperRules_mul (Toolkit.Statements.lp45HyperRules_mul (Toolkit.Statements.lp45HyperRules_pow (.var "x") (Toolkit.Statements.lp45HyperRules_add (.var "m") (.int (1)))) (Toolkit.Statements.lp45HyperRules_pow (Toolkit.Statements.lp45HyperRules_add (.var "a") (Toolkit.Statements.lp45HyperRules_mul (.var "b") (atan (Toolkit.Statements.lp45HyperRules_mul (.var "c") (Toolkit.Statements.lp45HyperRules_pow (.var "x") (.var "n")))))) (.var "p"))) (Toolkit.Statements.lp45HyperRules_pow (Toolkit.Statements.lp45HyperRules_add (.var "m") (.int (1))) (.int (-1)))) (Toolkit.Statements.lp45HyperRules_mul (.int (-1)) (Toolkit.Statements.lp45HyperRules_mul (Toolkit.Statements.lp45HyperRules_mul (Toolkit.Statements.lp45HyperRules_mul (Toolkit.Statements.lp45HyperRules_mul (Toolkit.Statements.lp45HyperRules_mul (.var "b") (.var "c")) (.var "n")) (.var "p")) (Toolkit.Statements.lp45HyperRules_pow (Toolkit.Statements.lp45HyperRules_add (.var "m") (.int (1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1",(Toolkit.Statements.lp45HyperRules_mul (Toolkit.Statements.lp45HyperRules_mul (Toolkit.Statements.lp45HyperRules_pow (.var "x") (Toolkit.Statements.lp45HyperRules_add (.var "m") (.var "n"))) (Toolkit.Statements.lp45HyperRules_pow (Toolkit.Statements.lp45HyperRules_add (.var "a") (Toolkit.Statements.lp45HyperRules_mul (.var "b") (atan (Toolkit.Statements.lp45HyperRules_mul (.var "c") (Toolkit.Statements.lp45HyperRules_pow (.var "x") (.var "n")))))) (Toolkit.Statements.lp45HyperRules_add (.var "p") (Toolkit.Statements.lp45HyperRules_mul (.int (-1)) (.int (1)))))) (Toolkit.Statements.lp45HyperRules_pow (Toolkit.Statements.lp45HyperRules_add (.int (1)) (Toolkit.Statements.lp45HyperRules_mul (Toolkit.Statements.lp45HyperRules_pow (.var "c") (.int (2))) (Toolkit.Statements.lp45HyperRules_pow (.var "x") (Toolkit.Statements.lp45HyperRules_mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "m", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .or (.eq (.var "p") (.int (1))) (.eq (.var "n") (.int (1))), .or (.eq (.var "p") (.int (1))) (.int (.var "m")), .ne (.var "m") (.int (-1))]
  priority := 5452
  description := "Rubi 5.3.2 cell 7 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp45HyperRules_revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#7", license := some "MIT"}]}

/-- Rubi 5.3.2, release cell 8. -/
def rule8 : CRule where
  id := "integration.release4173_5_3_2_r8"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m:8"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.lp45HyperRules_mul (Toolkit.Statements.lp45HyperRules_pow (.var "x") (.var "m")) (Toolkit.Statements.lp45HyperRules_pow (Toolkit.Statements.lp45HyperRules_add (.var "a") (Toolkit.Statements.lp45HyperRules_mul (.var "b") (atan (Toolkit.Statements.lp45HyperRules_pow (Toolkit.Statements.lp45HyperRules_mul (.var "c") (Toolkit.Statements.lp45HyperRules_pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")))
  result := (Toolkit.Statements.lp45HyperRules_add (Toolkit.Statements.lp45HyperRules_mul (Toolkit.Statements.lp45HyperRules_mul (Toolkit.Statements.lp45HyperRules_pow (.var "x") (Toolkit.Statements.lp45HyperRules_add (.var "m") (.int (1)))) (Toolkit.Statements.lp45HyperRules_pow (Toolkit.Statements.lp45HyperRules_add (.var "a") (Toolkit.Statements.lp45HyperRules_mul (.var "b") (atan (Toolkit.Statements.lp45HyperRules_pow (Toolkit.Statements.lp45HyperRules_mul (.var "c") (Toolkit.Statements.lp45HyperRules_pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))) (Toolkit.Statements.lp45HyperRules_pow (Toolkit.Statements.lp45HyperRules_add (.var "m") (.int (1))) (.int (-1)))) (Toolkit.Statements.lp45HyperRules_mul (Toolkit.Statements.lp45HyperRules_mul (Toolkit.Statements.lp45HyperRules_mul (Toolkit.Statements.lp45HyperRules_mul (Toolkit.Statements.lp45HyperRules_mul (.var "b") (.var "c")) (.var "n")) (.var "p")) (Toolkit.Statements.lp45HyperRules_pow (Toolkit.Statements.lp45HyperRules_add (.var "m") (.int (1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1",(Toolkit.Statements.lp45HyperRules_mul (Toolkit.Statements.lp45HyperRules_mul (Toolkit.Statements.lp45HyperRules_pow (.var "x") (Toolkit.Statements.lp45HyperRules_add (.var "m") (.var "n"))) (Toolkit.Statements.lp45HyperRules_pow (Toolkit.Statements.lp45HyperRules_add (.var "a") (Toolkit.Statements.lp45HyperRules_mul (.var "b") (atan (Toolkit.Statements.lp45HyperRules_pow (Toolkit.Statements.lp45HyperRules_mul (.var "c") (Toolkit.Statements.lp45HyperRules_pow (.var "x") (.var "n"))) (.int (-1)))))) (Toolkit.Statements.lp45HyperRules_add (.var "p") (Toolkit.Statements.lp45HyperRules_mul (.int (-1)) (.int (1)))))) (Toolkit.Statements.lp45HyperRules_pow (Toolkit.Statements.lp45HyperRules_add (.int (1)) (Toolkit.Statements.lp45HyperRules_mul (Toolkit.Statements.lp45HyperRules_pow (.var "c") (.int (2))) (Toolkit.Statements.lp45HyperRules_pow (.var "x") (Toolkit.Statements.lp45HyperRules_mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "m", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .or (.eq (.var "p") (.int (1))) (.eq (.var "n") (.int (1))), .or (.eq (.var "p") (.int (1))) (.int (.var "m")), .ne (.var "m") (.int (-1))]
  priority := 5453
  description := "Rubi 5.3.2 cell 8 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp45HyperRules_revision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#8", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule19 : CRule where
  id := "integration.release4173_5_3_2_r19"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m:19"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.app2 .mul (.pow (.var "d") (.var "n")) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.pow (.var "c") (.int (2))) (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  conditions := [.int (.var "n"), .ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "m", "n"]
  priority := 5464
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#19", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rule16 : CRule where
  id := "integration.release4173_5_3_2_r16"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m:16"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.var "c") (.int (-1))))))) (.var "p"))))]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (1)), .int (.var "n"), .gt (.int (0)) (.var "n")]
  independent := ["a", "b", "c", "m", "n", "p"]
  priority := 5461
  description := "Normalize the reciprocal argument of the inverse function inside a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#16", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.2 #15 -/
def rule19_listRule15 : CRule where
  id := "integration.rubi_5_3_2_r15"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.app2 .mul (.pow (.var "d") (.var "n")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int 2)))]
  priority := 9616
  description := "RUBI 5.3.2 #15"
  provenance := Toolkit.Statements.Helpers.integrationRec121_migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:15" "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#15"

/-- The heads `rule19_listRule15` uses, with their registered meanings. -/
noncomputable def rule19_listRule15.heads : List OSR.HeadSem := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.2 #16 -/
def rule20 : CRule where
  id := "integration.rubi_5_3_2_r16"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.app2 .mul (.pow (.var "d") (.var "n")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))) (.int 2)))]
  priority := 15604
  description := "RUBI 5.3.2 #16"
  provenance := Toolkit.Statements.Helpers.integrationRec184_migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:16" "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#16"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := []

/-- RUBI 5.3.2 #13 -/
def rule15 : CRule where
  id := "integration.rubi_5_3_2_r13"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.var "c") (.int (-1)))) (.int (-1)))))) (.var "p"))))]
  independent := ["a", "b", "c", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 15625
  description := "RUBI 5.3.2 #13"
  provenance := Toolkit.Statements.Helpers.integrationRec184_migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:13" "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#13"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.2 #5 -/
def rule5 : CRule where
  id := "integration.rubi_5_3_2_r5"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int 2)))]
  priority := 19028
  description := "RUBI 5.3.2 #5"
  provenance := Toolkit.Statements.Helpers.integrationRec194_migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:5" "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#5"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.2 #6 -/
def rule6 : CRule where
  id := "integration.rubi_5_3_2_r6"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))) (.int 2)))]
  priority := 19668
  description := "RUBI 5.3.2 #6"
  provenance := Toolkit.Statements.Helpers.integrationRec196_migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:6" "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#6"

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := []

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 5.3.2 #9 -/
def rule9 : CRule where
  id := "integration.rubi_5_3_2_r9"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 206135
  description := "RUBI 5.3.2 #9"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:9" "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#9"

/-- RUBI 5.3.2 #10 -/
def rule10 : CRule where
  id := "integration.rubi_5_3_2_r10"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 206136
  description := "RUBI 5.3.2 #10"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:10" "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#10"

/-- RUBI 5.3.2 #19 -/
def rule23 : CRule where
  id := "integration.rubi_5_3_2_r19"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["d", "m", "a", "b", "c", "n", "p"]
  priority := 206149
  description := "RUBI 5.3.2 #19"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:19" "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#19"

/-- RUBI 5.3.2 #20 -/
def rule24 : CRule where
  id := "integration.rubi_5_3_2_r20"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))))]
  independent := ["d", "m", "a", "b", "c", "n", "p"]
  priority := 206150
  description := "RUBI 5.3.2 #20"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:20" "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#20"

end

end OSR.Rubi.S5_3_2
