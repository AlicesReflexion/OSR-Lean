module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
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

/-! # Rubi section 2.3: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S2_3

section
open OSR OSR.Calculus

def rule98 : CRule where
  id := "integration.release4173_2_3_r98"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:98"
  x := "x"
  shape := .antideriv
  body := Toolkit.Statements.lp47NestedExponential_input
  result := Toolkit.Statements.lp47NestedExponential_mul (Toolkit.Statements.lp47NestedExponential_mul Toolkit.Statements.u Toolkit.Statements.lp47NestedExponential_input) (.pow Toolkit.Statements.lp47NestedExponential_den (.int (-1)))
  conditions := [.eq (Toolkit.Statements.lp47NestedExponential_mul (Toolkit.Statements.lp47NestedExponential_v "m") (Toolkit.Statements.lp47NestedExponential_v "n")) (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "F") (.int 1)]
  independent := ["F","a","b","c","d","m","n"]
  priority := 2778
  description := "Integrate an exponential whose two nested powers have reciprocal exponents."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#98", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rule83 : CRule where
  id := "integration.release4173_2_3_r83"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:83"
  x := "x"
  shape := .antiderivRec
  body := Toolkit.Statements.lp49ExpSplit_input
  result := Toolkit.Statements.lp49ExpSplit_v "I1"
  integrals := [("I1",Toolkit.Statements.lp49ExpSplit_residual)]
  independent := ["F","a","b","u","v","z"]
  conditions := [.ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 2764
  description := "Split an exponential whose exponent contains a logarithm."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4",locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#83",license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule12 : CRule where
  id := "integration.release4173_2_3_r12"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:12"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app1 .ln (.var "F"))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  conditions := [.int (.app2 .mul (.int (2)) (.pow (.var "n") (.int (-1)))), .int (.var "n"), .gt (.int (0)) (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  independent := ["F", "a", "b", "c", "d", "n"]
  priority := 2695
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#12", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule27 : CRule where
  id := "integration.release4173_2_3_r27"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:27"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2)))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1))))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))))))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.pow (.var "f") (.int (2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "f") (.int (2))) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.pow (.var "d") (.int (2)))) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "f") (.int (2))) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2)))))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (2)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (0)), .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  independent := ["F", "a", "b", "c", "d", "e", "f", "m"]
  priority := 2710
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#27", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule28 : CRule where
  id := "integration.release4173_2_3_r28"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:28"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (0)), .int (.var "n"), .gt (.var "n") (.int (2)), .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  independent := ["F", "a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 2711
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#28", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule44 : CRule where
  id := "integration.release4173_2_3_r44"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:44"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))) (.pow (.var "e") (.int (2)))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "c")) (.var "d"))) (.int (0)), .gt (.var "m") (.int (1)),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  independent := ["F", "a", "b", "c", "d", "e", "m"]
  priority := 2727
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#44", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule46 : CRule where
  id := "integration.release4173_2_3_r46"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:46"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "e") (.int (2))) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int (2)))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "c")) (.var "d"))) (.int (0)), .gt (.int (-1)) (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  independent := ["F", "a", "b", "c", "d", "e", "m"]
  priority := 2729
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#46", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule70 : CRule where
  id := "integration.release4173_2_3_r70"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:70"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app2 .add (.var "p") (.int (1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.app2 .add (.var "p") (.int (1)))) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))))]
  conditions := [.ne (.var "p") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "F") (.int 1)]
  independent := ["F", "a", "b", "c", "d", "e", "n", "p"]
  priority := 2751
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#70", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule71 : CRule where
  id := "integration.release4173_2_3_r71"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:71"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.app2 .add (.var "p") (.int (1)))) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "m") (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.app2 .add (.var "p") (.int (1)))) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))), ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.app2 .add (.var "p") (.int (1))))))]
  conditions := [.ne (.var "p") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "F") (.int 1)]
  independent := ["F", "a", "b", "c", "d", "e", "m", "n", "p"]
  priority := 2752
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#71", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule95 : CRule where
  id := "integration.release4173_2_3_r95"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:95"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.var "n")) (.app1 .ln (.var "F"))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")))) (.int (-1)))))]
  conditions := [.ge (.int (0)) (.var "a"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  independent := ["F", "a", "b", "c", "d", "e", "n"]
  priority := 2776
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#95", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.17.3.0 (pinned source), 2.3 #1, with its original independence condition. -/
def listRule1 : CRule where
  id := "integration.rubi_2_3_r1"
  legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:1"
  shape := .antideriv; x := "x"
  body := Toolkit.Statements.Helpers.body
  result := Toolkit.Statements.Helpers.integrationExpPower_mul Toolkit.Statements.Helpers.body (Toolkit.Statements.Helpers.integrationExpPower_inv (Toolkit.Statements.Helpers.integrationExpPower_mul (Toolkit.Statements.Helpers.integrationExpPower_mul (Toolkit.Statements.Helpers.integrationExpPower_mul (Toolkit.Statements.Helpers.integrationExpPower_v "b") (Toolkit.Statements.Helpers.integrationExpPower_v "c")) (Toolkit.Statements.Helpers.integrationExpPower_v "n")) (.app1 .ln (Toolkit.Statements.Helpers.integrationExpPower_v "F"))))
  independent := ["F", "a", "b", "c", "n"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 810
  description := "RUBI 2.3 #1: nested exponential with linear exponent"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi:2 Exponentials/2.3 Miscellaneous exponentials:1", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT" },
    { name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#1", revision := some "61e9c18ea248061cd83c67882f7c91a73cef912d", license := some "MIT" }] }

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule36 : CRule where
  id := "integration.rubi_2_3_r32"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))
  result := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.var "b")) (.pow (.var "d") (.int (-1)))))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "h", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 3620
  description := "RUBI 2.3 #32"
  provenance := Toolkit.Statements.Helpers.integrationRec14_migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:32" "2 Exponentials/2.3 Miscellaneous exponentials.m#32"

def rule37 : CRule where
  id := "integration.rubi_2_3_r33"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "b") (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "h", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 3630
  description := "RUBI 2.3 #33"
  provenance := Toolkit.Statements.Helpers.integrationRec14_migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:33" "2 Exponentials/2.3 Miscellaneous exponentials.m#33"

def rule43 : CRule where
  id := "integration.rubi_2_3_r39"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:39"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .ln (.var "F"))) (.int (-1))))
  independent := ["F", "a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 3640
  description := "RUBI 2.3 #39"
  provenance := Toolkit.Statements.Helpers.integrationRec14_migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:39" "2 Exponentials/2.3 Miscellaneous exponentials.m#39"

def rule44_listRule40 : CRule where
  id := "integration.rubi_2_3_r40"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "e") (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["F", "a", "b", "c", "d", "e", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 3650
  description := "RUBI 2.3 #40"
  provenance := Toolkit.Statements.Helpers.integrationRec14_migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:40" "2 Exponentials/2.3 Miscellaneous exponentials.m#40"

def rule46_listRule42 : CRule where
  id := "integration.rubi_2_3_r42"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["F", "a", "b", "c", "d", "e", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 3660
  description := "RUBI 2.3 #42"
  provenance := Toolkit.Statements.Helpers.integrationRec14_migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:42" "2 Exponentials/2.3 Miscellaneous exponentials.m#42"

def rule65 : CRule where
  id := "integration.rubi_2_3_r54"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "r") (.app2 .mul (.var "s") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))
  result := (.app2 .mul (.pow (.var "G") (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "g")) (.pow (.var "d") (.int (-1))))) (.var "h"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "r") (.app2 .mul (.var "s") (.var "x"))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))))]
  independent := ["F", "G", "H", "a", "b", "c", "d", "e", "f", "g", "h", "r", "s", "t", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "p")) (.app1 .ln (.var "F"))) (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G")))) (.int 0),
    .int (.var "p"),
    .ne (.var "h") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "t") (.int 0),
    .ne (.var "s") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "G") (.int 1),
    .ne (.var "H") (.int 1),
    .ne (.var "F") (.int 1)]
  priority := 3680
  description := "RUBI 2.3 #54"
  provenance := Toolkit.Statements.Helpers.integrationRec14_migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:54" "2 Exponentials/2.3 Miscellaneous exponentials.m#54"

def rule91 : CRule where
  id := "integration.rubi_2_3_r76"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:76"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.app1 .ln (.var "F"))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.var "n")) (.app1 .ln (.var "F"))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.var "n")) (.app1 .ln (.var "F"))))) (.pow (.var "F") (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.int 2)))))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "h", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "h"))) (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 3690
  description := "RUBI 2.3 #76"
  provenance := Toolkit.Statements.Helpers.integrationRec14_migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:76" "2 Exponentials/2.3 Miscellaneous exponentials.m#76"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 2.3 #13 -/
def rule15 : CRule where
  id := "integration.rubi_2_3_r13"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "n")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app1 .ln (.var "F"))) (.int (-1))))
  independent := ["F", "a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 5490
  description := "RUBI 2.3 #13"
  provenance := Toolkit.Statements.Helpers.integrationRec29_migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:13" "2 Exponentials/2.3 Miscellaneous exponentials.m#13"

/-- RUBI 2.3 #37 -/
def rule41 : CRule where
  id := "integration.rubi_2_3_r37"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:37"
  shape := .antiderivRec; x := "x"
  body := (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  result := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))) (.var "I1"))
  integrals := [("I1", (.pow (.var "F") (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))))]
  independent := ["F", "a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 5500
  description := "RUBI 2.3 #37"
  provenance := Toolkit.Statements.Helpers.integrationRec29_migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:37" "2 Exponentials/2.3 Miscellaneous exponentials.m#37"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 2.3 #11 -/
def rule12_listRule11 : CRule where
  id := "integration.rubi_2_3_r11"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:11"
  shape := .antiderivRec; x := "x"
  body := (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.app1 .ln (.var "F"))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  independent := ["F", "a", "b", "c", "d", "n"]
  conditions := [.int (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 910
  description := "RUBI 2.3 #11"
  provenance := Toolkit.Statements.Helpers.integrationRec3_migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:11" "2 Exponentials/2.3 Miscellaneous exponentials.m#11"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 2.3 #24 -/
def rule28_listRule24 : CRule where
  id := "integration.rubi_2_3_r24"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 2),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 1660
  description := "RUBI 2.3 #24"
  provenance := Toolkit.Statements.Helpers.integrationRec5_migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:24" "2 Exponentials/2.3 Miscellaneous exponentials.m#24"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 2.3 #23 -/
def rule27_listRule23 : CRule where
  id := "integration.rubi_2_3_r23"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "f") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.var "d") (.int 2))) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 2200
  description := "RUBI 2.3 #23"
  provenance := Toolkit.Statements.Helpers.integrationRec6_migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:23" "2 Exponentials/2.3 Miscellaneous exponentials.m#23"

/-- RUBI 2.3 #26 -/
def rule30 : CRule where
  id := "integration.rubi_2_3_r26"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 2210
  description := "RUBI 2.3 #26"
  provenance := Toolkit.Statements.Helpers.integrationRec6_migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:26" "2 Exponentials/2.3 Miscellaneous exponentials.m#26"

/-- RUBI 2.3 #35 -/
def rule39 : CRule where
  id := "integration.rubi_2_3_r35"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "h", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 2220
  description := "RUBI 2.3 #35"
  provenance := Toolkit.Statements.Helpers.integrationRec6_migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:35" "2 Exponentials/2.3 Miscellaneous exponentials.m#35"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 2.3 #8 -/
def rule9 : CRule where
  id := "integration.rubi_2_3_r8"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:8"
  shape := .antideriv; x := "x"
  body := (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app1 .ln (.var "F"))) (.int (-1))))
  independent := ["F", "a", "b", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203319
  description := "RUBI 2.3 #8"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:8" "2 Exponentials/2.3 Miscellaneous exponentials.m#8"

/-- RUBI 2.3 #15 -/
def rule17 : CRule where
  id := "integration.rubi_2_3_r15"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:15"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))))]
  substs := [("I1", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))))]
  independent := ["c", "d", "m", "F", "a", "b", "n"]
  conditions := [.eq (.var "n") (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203327
  description := "RUBI 2.3 #15"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:15" "2 Exponentials/2.3 Miscellaneous exponentials.m#15"

/-- RUBI 2.3 #16 -/
def rule18 : CRule where
  id := "integration.rubi_2_3_r16"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  independent := ["c", "d", "m", "F", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))) (.pow (.var "n") (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0),
    .gt (.int 5) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .int (.var "n"),
    .or (.gt (.var "n") (.int 0)) (.gt (.var "n") (.var "m")),
    .or (.gt (.var "n") (.int 0)) (.gt (.int 0) (.var "n")),
    .or (.gt (.app2 .add (.var "m") (.int 1)) (.var "n")) (.gt (.var "n") (.var "m")),
    .or (.gt (.app2 .add (.var "m") (.int 1)) (.var "n")) (.gt (.int 0) (.var "n")),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203328
  description := "RUBI 2.3 #16"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:16" "2 Exponentials/2.3 Miscellaneous exponentials.m#16"

/-- RUBI 2.3 #18 -/
def rule20 : CRule where
  id := "integration.rubi_2_3_r18"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.app1 .ln (.var "F"))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.var "n"))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  independent := ["c", "d", "m", "F", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))) (.pow (.var "n") (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int (-4)),
    .gt (.int 5) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .int (.var "n"),
    .or (.gt (.var "n") (.int 0)) (.gt (.app2 .mul (.int (-1)) (.var "n")) (.int 0)),
    .or (.gt (.var "n") (.int 0)) (.ge (.app2 .add (.var "m") (.int 1)) (.app2 .mul (.int (-1)) (.var "n"))),
    .or (.gt (.int (-1)) (.var "m")) (.gt (.app2 .mul (.int (-1)) (.var "n")) (.int 0)),
    .or (.gt (.int (-1)) (.var "m")) (.ge (.app2 .add (.var "m") (.int 1)) (.app2 .mul (.int (-1)) (.var "n"))),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203330
  description := "RUBI 2.3 #18"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:18" "2 Exponentials/2.3 Miscellaneous exponentials.m#18"

/-- RUBI 2.3 #20 -/
def rule23 : CRule where
  id := "integration.rubi_2_3_r20"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  independent := ["e", "f", "m", "F", "a", "b", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.app2 .mul (.int 2) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))),
    .nint (.var "m"),
    .ne (.var "f") (.var "d"),
    .ne (.app2 .mul (.var "c") (.var "e")) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203333
  description := "RUBI 2.3 #20"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:20" "2 Exponentials/2.3 Miscellaneous exponentials.m#20"

/-- RUBI 2.3 #22 -/
def rule26 : CRule where
  id := "integration.rubi_2_3_r22"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "d") (.int 2))) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "f") (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "d") (.int 2))) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))))]
  independent := ["e", "f", "m", "F", "a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .rat (.var "m"),
    .nint (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203336
  description := "RUBI 2.3 #22"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:22" "2 Exponentials/2.3 Miscellaneous exponentials.m#22"

/-- RUBI 2.3 #25 -/
def rule29 : CRule where
  id := "integration.rubi_2_3_r25"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "f") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.pow (.var "f") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1)))))]
  independent := ["F", "a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203339
  description := "RUBI 2.3 #25"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:25" "2 Exponentials/2.3 Miscellaneous exponentials.m#25"

/-- RUBI 2.3 #27 -/
def rule31 : CRule where
  id := "integration.rubi_2_3_r27"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1)))))]
  independent := ["F", "a", "b", "c", "d", "n", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)]
  priority := 203341
  description := "RUBI 2.3 #27"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:27" "2 Exponentials/2.3 Miscellaneous exponentials.m#27"

/-- RUBI 2.3 #31 -/
def rule35 : CRule where
  id := "integration.rubi_2_3_r31"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:31"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "h")) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "b")) (.var "x")) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int (-1)))))) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "h"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203345
  description := "RUBI 2.3 #31"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:31" "2 Exponentials/2.3 Miscellaneous exponentials.m#31"

/-- RUBI 2.3 #34 -/
def rule38 : CRule where
  id := "integration.rubi_2_3_r34"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "h") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h")))) (.pow (.var "h") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.int (-1)))))]
  independent := ["F", "e", "f", "a", "b", "c", "d", "g", "h"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203348
  description := "RUBI 2.3 #34"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:34" "2 Exponentials/2.3 Miscellaneous exponentials.m#34"

/-- RUBI 2.3 #36 -/
def rule40 : CRule where
  id := "integration.rubi_2_3_r36"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:36"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x")))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "h") (.app2 .add (.app2 .mul (.var "d") (.var "i")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "j")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .add (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "i")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "j")))) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "i")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "j"))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "f")) (.var "x")) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "i")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "j"))) (.int (-1)))))) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["F", "e", "f", "a", "b", "c", "d", "g", "h", "i", "j"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203350
  description := "RUBI 2.3 #36"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:36" "2 Exponentials/2.3 Miscellaneous exponentials.m#36"

/-- RUBI 2.3 #43 -/
def rule47 : CRule where
  id := "integration.rubi_2_3_r43"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))]
  independent := ["d", "e", "F", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203357
  description := "RUBI 2.3 #43"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:43" "2 Exponentials/2.3 Miscellaneous exponentials.m#43"

/-- RUBI 2.3 #44 -/
def rule48 : CRule where
  id := "integration.rubi_2_3_r44"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "e") (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["d", "e", "m", "F", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203358
  description := "RUBI 2.3 #44"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:44" "2 Exponentials/2.3 Miscellaneous exponentials.m#44"

/-- RUBI 2.3 #45 -/
def rule49 : CRule where
  id := "integration.rubi_2_3_r45"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["d", "e", "m", "F", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203359
  description := "RUBI 2.3 #45"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:45" "2 Exponentials/2.3 Miscellaneous exponentials.m#45"

/-- RUBI 2.3 #46 -/
def rule50 : CRule where
  id := "integration.rubi_2_3_r46"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["d", "e", "m", "F", "a", "b", "c"]
  priority := 203360
  description := "RUBI 2.3 #46"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:46" "2 Exponentials/2.3 Miscellaneous exponentials.m#46"

/-- RUBI 2.3 #48 -/
def rule53 : CRule where
  id := "integration.rubi_2_3_r48"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:48"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "n")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")))]
  substs := [("I1", (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")))]
  independent := ["F", "e", "c", "d", "n", "a", "b", "p"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203363
  description := "RUBI 2.3 #48"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:48" "2 Exponentials/2.3 Miscellaneous exponentials.m#48"

/-- RUBI 2.3 #49 -/
def rule54 : CRule where
  id := "integration.rubi_2_3_r49"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.var "m")) (.pow (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")))) (.var "p"))))]
  independent := ["G", "h", "f", "g", "m", "a", "b", "F", "e", "c", "d", "n", "p"]
  conditions := [.eq (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "n")) (.app1 .ln (.var "F"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.var "m")) (.app1 .ln (.var "G"))),
    .ne (.var "h") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "G") (.int 1),
    .ne (.var "F") (.int 1)]
  priority := 203364
  description := "RUBI 2.3 #49"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:49" "2 Exponentials/2.3 Miscellaneous exponentials.m#49"

/-- RUBI 2.3 #50 -/
def rule57 : CRule where
  id := "integration.rubi_2_3_r50"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:50"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))))]
  independent := ["G", "h", "f", "g", "a", "b", "F", "e", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0)]
  priority := 203367
  description := "RUBI 2.3 #50"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:50" "2 Exponentials/2.3 Miscellaneous exponentials.m#50"

/-- RUBI 2.3 #52 -/
def rule59 : CRule where
  id := "integration.rubi_2_3_r52"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:52"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))))]
  independent := ["G", "h", "f", "g", "a", "b", "F", "e", "c", "d", "p"]
  conditions := [.or (.nint (.var "p")) (.ge (.var "p") (.int 0)),
    .ge (.int 0) (.var "a"),
    .ne (.var "h") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "G") (.int 1),
    .ne (.var "F") (.int 1)]
  priority := 203369
  description := "RUBI 2.3 #52"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:52" "2 Exponentials/2.3 Miscellaneous exponentials.m#52"

/-- RUBI 2.3 #55 -/
def rule66 : CRule where
  id := "integration.rubi_2_3_r55"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "r") (.app2 .mul (.var "s") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "r") (.app2 .mul (.var "s") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))))]
  independent := ["G", "h", "f", "g", "H", "t", "r", "s", "a", "b", "F", "e", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0)]
  priority := 203374
  description := "RUBI 2.3 #55"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:55" "2 Exponentials/2.3 Miscellaneous exponentials.m#55"

/-- RUBI 2.3 #62 -/
def rule77 : CRule where
  id := "integration.rubi_2_3_r62"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:62"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["F", "g", "d", "e", "n", "a", "b", "c"]
  priority := 203385
  description := "RUBI 2.3 #62"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:62" "2 Exponentials/2.3 Miscellaneous exponentials.m#62"

/-- RUBI 2.3 #63 -/
def rule78 : CRule where
  id := "integration.rubi_2_3_r63"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["F", "g", "d", "e", "n", "a", "c"]
  priority := 203386
  description := "RUBI 2.3 #63"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:63" "2 Exponentials/2.3 Miscellaneous exponentials.m#63"

/-- RUBI 2.3 #67 -/
def rule82 : CRule where
  id := "integration.rubi_2_3_r67"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app1 .exp (.var "x")) (.pow (.var "x") (.var "m"))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app1 .exp (.var "x")) (.pow (.var "x") (.var "m"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "n") (.int 1)) (.int (-1)))) (.var "I1")) (.app2 .mul (.var "m") (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.app1 .exp (.var "x")) (.pow (.var "x") (.var "m"))) (.app2 .add (.var "n") (.int 1)))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app1 .exp (.var "x")) (.pow (.var "x") (.var "m"))) (.var "n"))))]
  independent := ["m", "n"]
  conditions := [.rat (.var "m"),
    .rat (.var "n"),
    .gt (.var "m") (.int 0),
    .gt (.int 0) (.var "n"),
    .ne (.var "n") (.int (-1))]
  priority := 203390
  description := "RUBI 2.3 #67"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:67" "2 Exponentials/2.3 Miscellaneous exponentials.m#67"

/-- RUBI 2.3 #69 -/
def rule84 : CRule where
  id := "integration.rubi_2_3_r69"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:69"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.var "F") (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.int 2))))))
  result := (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app1 .ln (.var "F"))) (.app2 .mul (.var "x") (.pow (.var "n") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app1 .ln (.var "F"))) (.pow (.var "x") (.int 2))))))]
  substs := [("I1", (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))]
  independent := ["F", "f", "a", "b", "c", "d", "e", "n"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203392
  description := "RUBI 2.3 #69"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:69" "2 Exponentials/2.3 Miscellaneous exponentials.m#69"

/-- RUBI 2.3 #70 -/
def rule85 : CRule where
  id := "integration.rubi_2_3_r70"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:70"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.int 2)))))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "h") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app1 .ln (.var "F"))) (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.var "x")) (.pow (.var "n") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app1 .ln (.var "F"))) (.pow (.var "x") (.int 2))))))]
  substs := [("I1", (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))]
  independent := ["g", "h", "m", "F", "f", "a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "h"))) (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203393
  description := "RUBI 2.3 #70"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:70" "2 Exponentials/2.3 Miscellaneous exponentials.m#70"

/-- RUBI 2.3 #71 -/
def rule86 : CRule where
  id := "integration.rubi_2_3_r71"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:71"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.int 2)))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int 2)))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "h"))) (.app2 .mul (.var "h") (.var "x"))) (.var "m"))))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["g", "h", "m", "F", "f", "a", "b", "c", "d", "e", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203394
  description := "RUBI 2.3 #71"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:71" "2 Exponentials/2.3 Miscellaneous exponentials.m#71"

/-- RUBI 2.3 #72 -/
def rule87 : CRule where
  id := "integration.rubi_2_3_r72"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:72"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.int 2)))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.int 2))))))))]
  independent := ["g", "h", "m", "F", "f", "a", "b", "c", "d", "e", "n"]
  priority := 203395
  description := "RUBI 2.3 #72"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:72" "2 Exponentials/2.3 Miscellaneous exponentials.m#72"

/-- RUBI 2.3 #73 -/
def rule88 : CRule where
  id := "integration.rubi_2_3_r73"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:73"
  shape := .antiderivRec; x := "x"
  body := (.pow (.var "F") (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2))))
  result := (.app2 .mul (.pow (.var "c") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.app1 .ln (.var "F")))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.var "n")) (.app1 .ln (.var "F")))) (.pow (.var "F") (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.int 2)))))))]
  independent := ["F", "f", "a", "b", "c", "d", "e", "n"]
  conditions := [.int (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.app1 .ln (.var "F"))),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203396
  description := "RUBI 2.3 #73"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:73" "2 Exponentials/2.3 Miscellaneous exponentials.m#73"

/-- RUBI 2.3 #74 -/
def rule89 : CRule where
  id := "integration.rubi_2_3_r74"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:74"
  shape := .antiderivRec; x := "x"
  body := (.pow (.var "F") (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.app1 .ln (.var "F")))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.var "n")) (.app1 .ln (.var "F")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.var "n")) (.app1 .ln (.var "F")))) (.pow (.var "F") (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.int 2)))))))]
  independent := ["F", "f", "a", "b", "c", "d", "e", "n"]
  conditions := [.nint (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.app1 .ln (.var "F"))),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203397
  description := "RUBI 2.3 #74"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:74" "2 Exponentials/2.3 Miscellaneous exponentials.m#74"

/-- RUBI 2.3 #75 -/
def rule90 : CRule where
  id := "integration.rubi_2_3_r75"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:75"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "h") (.var "m")) (.pow (.var "c") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.app1 .ln (.var "F"))))) (.pow (.pow (.var "e") (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.var "n")) (.app1 .ln (.var "F"))))) (.pow (.var "F") (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.int 2)))))))]
  independent := ["g", "h", "m", "F", "f", "a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "h"))) (.int 0),
    .int (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.app1 .ln (.var "F"))),
    .or (.int (.var "m")) (.eq (.var "h") (.var "e")),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203398
  description := "RUBI 2.3 #75"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:75" "2 Exponentials/2.3 Miscellaneous exponentials.m#75"

/-- RUBI 2.3 #77 -/
def rule92 : CRule where
  id := "integration.rubi_2_3_r77"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:77"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int 2)))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "h"))) (.app2 .mul (.var "h") (.var "x"))) (.var "m"))))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["g", "h", "m", "F", "f", "a", "b", "c", "d", "e", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203400
  description := "RUBI 2.3 #77"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:77" "2 Exponentials/2.3 Miscellaneous exponentials.m#77"

/-- RUBI 2.3 #78 -/
def rule93 : CRule where
  id := "integration.rubi_2_3_r78"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:78"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2))))))]
  independent := ["g", "h", "m", "F", "f", "a", "b", "c", "d", "e", "n"]
  priority := 203401
  description := "RUBI 2.3 #78"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:78" "2 Exponentials/2.3 Miscellaneous exponentials.m#78"

/-- RUBI 2.3 #79 -/
def rule94 : CRule where
  id := "integration.rubi_2_3_r79"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:79"
  shape := .antiderivSubst; x := "x"
  body := (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "n")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")))]
  independent := ["a", "b", "F", "e", "c", "d", "n"]
  conditions := [.gt (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203402
  description := "RUBI 2.3 #79"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:79" "2 Exponentials/2.3 Miscellaneous exponentials.m#79"

/-- RUBI 2.3 #81 -/
def rule97 : CRule where
  id := "integration.rubi_2_3_r81"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:81"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.pow (.var "F") (.var "v"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "F") (.var "v"))) (.var "n")) (.pow (.pow (.var "F") (.app2 .mul (.var "n") (.var "v"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.var "F") (.app2 .mul (.var "n") (.var "v")))))]
  independent := ["u", "a", "F", "v", "n"]
  conditions := [.nint (.var "n"),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "v") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203404
  description := "RUBI 2.3 #81"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:81" "2 Exponentials/2.3 Miscellaneous exponentials.m#81"

/-- RUBI 2.3 #86 -/
def rule108 : CRule where
  id := "integration.rubi_2_3_r86"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:86"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "g")) (.pow (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "F", "c", "d", "e", "f", "g", "n", "A", "B", "C"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203415
  description := "RUBI 2.3 #86"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:86" "2 Exponentials/2.3 Miscellaneous exponentials.m#86"

/-- RUBI 2.3 #87 -/
def rule109 : CRule where
  id := "integration.rubi_2_3_r87"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:87"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))))) (.var "n")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "g")) (.pow (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "F", "c", "d", "e", "f", "g", "n", "A", "C"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203416
  description := "RUBI 2.3 #87"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:87" "2 Exponentials/2.3 Miscellaneous exponentials.m#87"

/-- RUBI 2.3 #88 -/
def rule110 : CRule where
  id := "integration.rubi_2_3_r88"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:88"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "F", "c", "d", "e", "f", "g", "n", "A", "B", "C"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))))) (.int 0),
    .or (.nint (.var "n")) (.ge (.int 0) (.var "n"))]
  priority := 203417
  description := "RUBI 2.3 #88"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:88" "2 Exponentials/2.3 Miscellaneous exponentials.m#88"

/-- RUBI 2.3 #89 -/
def rule111 : CRule where
  id := "integration.rubi_2_3_r89"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:89"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))))) (.var "n")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))))) (.var "n")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "F", "c", "d", "e", "f", "g", "n", "A", "C"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
    .or (.nint (.var "n")) (.ge (.int 0) (.var "n"))]
  priority := 203418
  description := "RUBI 2.3 #89"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:89" "2 Exponentials/2.3 Miscellaneous exponentials.m#89"

/-- RUBI 2.3 #6 -/
def listRule6 : CRule where
  id := "integration.rubi_2_3_r6"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .ln (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.app1 .ln (.app2 .mul (.var "d") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app1 .ln (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "n") (.int 1)) (.int (-1))))
  independent := ["F", "c", "a", "b", "d", "n", "e", "h", "f", "g"]
  conditions := [.eq (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "h")) (.app2 .add (.var "n") (.int 1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "e")) (.app1 .ln (.var "F")))) (.int 0),
    .ne (.var "n") (.int (-1))]
  priority := 203424
  description := "RUBI 2.3 #6"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:6" "2 Exponentials/2.3 Miscellaneous exponentials.m#6"

/-- RUBI 2.3 #7 -/
def listRule7 : CRule where
  id := "integration.rubi_2_3_r7"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:7"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app1 .ln (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.app1 .ln (.app2 .mul (.var "d") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "x") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app1 .ln (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "n") (.int 1)) (.int (-1))))
  independent := ["m", "F", "c", "a", "b", "d", "n", "e", "h", "f", "g"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "h")) (.app2 .add (.var "n") (.int 1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "e")) (.app1 .ln (.var "F")))) (.int 0),
    .ne (.var "n") (.int (-1))]
  priority := 203425
  description := "RUBI 2.3 #7"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:7" "2 Exponentials/2.3 Miscellaneous exponentials.m#7"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 2.3 #1 -/
def rule1 : CRule where
  id := "integration.release4173_2_3_r1"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:1"
  shape := .antideriv; x := "x"
  body := (.pow (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.var "n"))
  result := (.app2 .mul (.pow (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.var "n")) (.pow (.app2 .mul (.app2 .mul (.var "n") (.app1 .ln (.var "F"))) (.var "v1")) (.int (-1))))
  independent := ["F", "v0", "v1", "n"]
  conditions := [.ne (.var "v1") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203311
  description := "Rubi 4.17.3.0 2.3 #1"
  provenance := release "2 Exponentials/2.3 Miscellaneous exponentials.m#1"

/-- Rubi 4.17.3.0 2.3 #4 -/
def rule4 : CRule where
  id := "integration.release4173_2_3_r4"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "v1") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1))))
  independent := ["d", "e", "m", "f", "g", "F", "v0", "v1"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "v1")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app1 .ln (.var "F")))) (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203314
  description := "Rubi 4.17.3.0 2.3 #4"
  provenance := release "2 Exponentials/2.3 Miscellaneous exponentials.m#4"

/-- Rubi 4.17.3.0 2.3 #7 -/
def rule7 : CRule where
  id := "integration.release4173_2_3_r7"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:7"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.pow (.app1 .ln (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.app1 .ln (.app2 .mul (.var "d") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.pow (.app1 .ln (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "n") (.int 1)) (.int (-1))))
  independent := ["F", "v0", "v1", "d", "n", "e", "h", "f", "g"]
  conditions := [.eq (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.app2 .add (.var "n") (.int 1))),
    .eq (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "v1") (.var "e")) (.app1 .ln (.var "F"))),
    .ne (.var "n") (.int (-1)),
    .ne (.var "v1") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203317
  description := "Rubi 4.17.3.0 2.3 #7"
  provenance := release "2 Exponentials/2.3 Miscellaneous exponentials.m#7"

/-- Rubi 4.17.3.0 2.3 #8 -/
def rule8 : CRule where
  id := "integration.release4173_2_3_r8"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.pow (.app1 .ln (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.app1 .ln (.app2 .mul (.var "d") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "x") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.pow (.app1 .ln (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "n") (.int 1)) (.int (-1))))
  independent := ["m", "F", "v0", "v1", "d", "n", "e", "h", "f", "g"]
  conditions := [.eq (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.app2 .add (.var "n") (.int 1))),
    .eq (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "v1") (.var "e")) (.app1 .ln (.var "F"))),
    .ne (.var "n") (.int (-1)),
    .ne (.var "v1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203318
  description := "Rubi 4.17.3.0 2.3 #8"
  provenance := release "2 Exponentials/2.3 Miscellaneous exponentials.m#8"

/-- RUBI 2.3 #38 -/
def rule42 : CRule where
  id := "integration.rubi_2_3_r38"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:38"
  shape := .antiderivRec; x := "x"
  body := (.pow (.var "F") (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.pow (.var "F") (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))))]
  independent := ["F", "v0", "v1", "v2"]
  conditions := [.ne (.var "v2") (.int 0),
    .or (.ne (.var "v0") (.int 0)) (.ne (.var "v1") (.int 0))]
  priority := 203352
  description := "RUBI 2.3 #38"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:38" "2 Exponentials/2.3 Miscellaneous exponentials.m#38"

/-- RUBI 2.3 #47 -/
def rule51 : CRule where
  id := "integration.rubi_2_3_r47"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))))))]
  independent := ["u0", "u1", "m", "F", "v0", "v1", "v2"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "v2") (.int 0),
    .or (.ne (.var "v0") (.int 0)) (.ne (.var "v1") (.int 0))]
  priority := 203361
  description := "RUBI 2.3 #47"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:47" "2 Exponentials/2.3 Miscellaneous exponentials.m#47"

/-- RUBI 2.3 #53 -/
def rule60 : CRule where
  id := "integration.rubi_2_3_r53"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))) (.var "p"))))]
  independent := ["G", "h", "u0", "u1", "a", "b", "F", "e", "v0", "v1", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0)]
  priority := 203370
  description := "RUBI 2.3 #53"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:53" "2 Exponentials/2.3 Miscellaneous exponentials.m#53"

/-- RUBI 2.3 #58 -/
def rule69 : CRule where
  id := "integration.rubi_2_3_r58"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))) (.var "p"))))]
  independent := ["G", "h", "u0", "u1", "H", "t", "w0", "w1", "a", "b", "F", "e", "v0", "v1", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "w1") (.int 0)]
  priority := 203377
  description := "RUBI 2.3 #58"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:58" "2 Exponentials/2.3 Miscellaneous exponentials.m#58"

/-- RUBI 2.3 #99 -/
def rule72 : CRule where
  id := "integration.rubi_2_3_r99"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:99"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .mul (.int 2) (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1)))))]
  independent := ["f", "g", "m", "a", "b", "F", "u0", "u1", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203380
  description := "RUBI 2.3 #99"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:99" "2 Exponentials/2.3 Miscellaneous exponentials.m#99"

/-- RUBI 2.3 #100 -/
def rule73 : CRule where
  id := "integration.rubi_2_3_r100"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:100"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .mul (.int 2) (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1)))))]
  independent := ["f", "g", "m", "F", "u0", "u1", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203381
  description := "RUBI 2.3 #100"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:100" "2 Exponentials/2.3 Miscellaneous exponentials.m#100"

/-- RUBI 2.3 #101 -/
def rule74 : CRule where
  id := "integration.rubi_2_3_r101"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:101"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app2 .add (.var "h") (.app2 .mul (.var "i") (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .mul (.int 2) (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "i"))) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "i")) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "i"))) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.app2 .mul (.int (-1)) (.var "i")))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1)))))]
  independent := ["f", "g", "m", "h", "i", "F", "u0", "u1", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "i") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203382
  description := "RUBI 2.3 #101"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:101" "2 Exponentials/2.3 Miscellaneous exponentials.m#101"

/-- Rubi 4.17.3.0 2.3 #76 -/
def rule76 : CRule where
  id := "integration.release4173_2_3_r76"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:76"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .mul (.int (-1)) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.int 2) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))) (.int (-1)))))]
  independent := ["a", "b", "F", "v0", "v1", "c"]
  conditions := [.ne (.var "v1") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203384
  description := "Rubi 4.17.3.0 2.3 #76"
  provenance := release "2 Exponentials/2.3 Miscellaneous exponentials.m#76"

/-- The heads `rule76` uses, with their registered meanings. -/
noncomputable def rule76.heads : List OSR.HeadSem := []

/-- RUBI 2.3 #82 -/
def rule101 : CRule where
  id := "integration.rubi_2_3_r82"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:82"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.var "F") (.app2 .mul (.var "n") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.app2 .mul (.int (-1)) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))) (.var "n"))))]
  independent := ["u", "a", "F", "v0", "v1", "b", "w0", "w1", "n"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "v1") (.int 0),
    .ne (.var "w1") (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203408
  description := "RUBI 2.3 #82"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:82" "2 Exponentials/2.3 Miscellaneous exponentials.m#82"

/-- RUBI 2.3 #83 -/
def rule102 : CRule where
  id := "integration.rubi_2_3_r83"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:83"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.app2 .mul (.var "b") (.pow (.var "G") (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.var "F") (.app2 .mul (.var "n") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .exp (.app2 .add (.app2 .mul (.app1 .ln (.var "G")) (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.var "F"))) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))) (.var "n"))))]
  independent := ["u", "a", "F", "v0", "v1", "b", "G", "w0", "w1", "n"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "v1") (.int 0),
    .ne (.var "w1") (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1),
    .ne (.var "G") (.int 1)]
  priority := 203409
  description := "RUBI 2.3 #83"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:83" "2 Exponentials/2.3 Miscellaneous exponentials.m#83"

/-- RUBI 2.3 #84 -/
def rule103 : CRule where
  id := "integration.rubi_2_3_r84"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:84"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))))) (.var "n")) (.pow (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "n") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.app2 .mul (.int (-1)) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))) (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.var "F") (.app2 .mul (.var "n") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.app2 .mul (.int (-1)) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))) (.var "n"))))]
  independent := ["u", "a", "F", "v0", "v1", "b", "w0", "w1", "n"]
  conditions := [.nint (.var "n"),
    .ne (.var "v1") (.int 0),
    .ne (.var "w1") (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203410
  description := "RUBI 2.3 #84"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:84" "2 Exponentials/2.3 Miscellaneous exponentials.m#84"

/-- RUBI 2.3 #85 -/
def rule104 : CRule where
  id := "integration.rubi_2_3_r85"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:85"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.app2 .mul (.var "b") (.pow (.var "G") (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.app2 .mul (.var "b") (.pow (.var "G") (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))))) (.var "n")) (.pow (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "n") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .exp (.app2 .add (.app2 .mul (.app1 .ln (.var "G")) (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.var "F"))) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))) (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.var "F") (.app2 .mul (.var "n") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .exp (.app2 .add (.app2 .mul (.app1 .ln (.var "G")) (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.var "F"))) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))) (.var "n"))))]
  independent := ["u", "a", "F", "v0", "v1", "b", "G", "w0", "w1", "n"]
  conditions := [.nint (.var "n"),
    .ne (.var "v1") (.int 0),
    .ne (.var "w1") (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1),
    .ne (.var "G") (.int 1)]
  priority := 203411
  description := "RUBI 2.3 #85"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:85" "2 Exponentials/2.3 Miscellaneous exponentials.m#85"

/-- RUBI 2.3 #61 -/
def listRule61 : CRule where
  id := "integration.rubi_2_3_r61"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .mul (.int (-1)) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.int 2) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))) (.int (-1)))))]
  independent := ["a", "b", "F", "v0", "v1", "c"]
  conditions := [.ne (.var "v1") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203428
  description := "RUBI 2.3 #61"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:61" "2 Exponentials/2.3 Miscellaneous exponentials.m#61"

/-- The heads `listRule61` uses, with their registered meanings. -/
noncomputable def listRule61.heads : List OSR.HeadSem := []

/-- RUBI 2.3 #90 -/
def listRule90 : CRule where
  id := "integration.rubi_2_3_r90"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:90"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "w1") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "v1") (.var "c")) (.var "u1")) (.app1 .ln (.var "F"))) (.int (-1))))
  independent := ["u0", "u1", "m", "F", "c", "v0", "v1", "w0", "w1"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "w1") (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "u1") (.var "w1")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "v1")) (.var "c")) (.app2 .add (.app2 .mul (.var "u1") (.var "w0")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "u0")) (.var "w1")))) (.app1 .ln (.var "F")))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203429
  description := "RUBI 2.3 #90"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:90" "2 Exponentials/2.3 Miscellaneous exponentials.m#90"

end

end OSR.Rubi.S2_3
