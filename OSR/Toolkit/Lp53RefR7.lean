module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def lp53RefR7_repo : String := "OpenSymbolicRules/Integration"

def lp53RefR7_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def lp53RefR7_r35 : CRule where
  id := "integration.release4173_4_7_9_r44"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:44"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.int (2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.app1 .exp (.app2 .mul (.var "ImaginaryI") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.int (2)) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (2)) (.var "ImaginaryI")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.app1 .exp (.app2 .mul (.var "ImaginaryI") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (2)) (.var "ImaginaryI")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1))))))]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0))]
  independent := ["ImaginaryI", "a", "b", "c", "d"]
  priority := 5160
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#44", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def lp53RefR7_r36 : CRule where
  id := "integration.release4173_4_7_9_r45"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:45"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.int (2)) (.int (-1)))) (.app2 .mul (.app1 .exp (.app2 .mul (.var "ImaginaryI") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.int (2)) (.int (-1))))) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (2)) (.var "ImaginaryI")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.var "ImaginaryI") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (2)) (.var "ImaginaryI")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1))))))]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0))]
  independent := ["ImaginaryI", "a", "b", "c", "d"]
  priority := 5161
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#45", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

end OSR.Toolkit
