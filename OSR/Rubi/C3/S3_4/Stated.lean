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

/-! # Rubi section 3.4: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_4

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule2 : CRule where
  id := "integration.release4173_3_4_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m:2"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p"))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p"))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.var "p")) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  independent := ["c", "d", "e", "n", "p"]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))]
  priority := 2981
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := []

def rule4 : CRule where
  id := "integration.release4173_3_4_r4"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m:4"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q"))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.var "p")) (.var "q")) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  conditions := [.int (.var "q"), .gt (.var "q") (.int (0)), .or (.eq (.var "q") (.int (1))) (.int (.var "n")),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "n", "p", "q"]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))]
  priority := 2983
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#4", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := []

def rule10 : CRule where
  id := "integration.release4173_3_4_r10"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m:10"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p"))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  priority := 2988
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#10", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule12 : CRule where
  id := "integration.release4173_3_4_r12"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m:12"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.var "p")) (.var "q")) (.pow (.app2 .mul (.pow (.var "f") (.var "n")) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  conditions := [.int (.var "q"), .gt (.var "q") (.int (1)), .int (.var "n"), .ne (.var "m") (.int (-1)),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p", "q"]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))]
  priority := 2990
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#12", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := []

end

section
open OSR OSR.Calculus Filter Topology

def Helpers.logBin : String := "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p"

/-- `log(c (d + e x^n)^p)`. -/
abbrev Helpers.logBinExpr : Expr :=
  Toolkit.Statements.Helpers.integrationRec_ln (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "c") (.pow (Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "d") (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "e") (.pow Toolkit.Statements.Helpers.integrationRec_x (Toolkit.Statements.Helpers.integrationRec_v "n")))) (Toolkit.Statements.Helpers.integrationRec_v "p")))

/-- `Int[Log[c (d + e x^n)^p], x] := x Log[c (d + e x^n)^p]
- e n p Int[x^n/(d + e x^n), x]`. -/
def rule2_logPowerBinomial : CRule where
  id := "integration.log_power_binomial"; legacyId := some s!"{Helpers.logBin}:1"
  shape := .antiderivRec; x := "x"
  body := Helpers.logBinExpr
  result := Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_mul Toolkit.Statements.Helpers.integrationRec_x Helpers.logBinExpr) (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_mul (.int (-1)) (Toolkit.Statements.Helpers.integrationRec_v "e")) (Toolkit.Statements.Helpers.integrationRec_v "n")) (Toolkit.Statements.Helpers.integrationRec_v "p")) (Toolkit.Statements.Helpers.integrationRec_v "I1"))
  integrals := [("I1", Toolkit.Statements.Helpers.integrationRec_mul (.pow Toolkit.Statements.Helpers.integrationRec_x (Toolkit.Statements.Helpers.integrationRec_v "n")) (Toolkit.Statements.Helpers.integrationRec_inv (Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "d") (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "e") (.pow Toolkit.Statements.Helpers.integrationRec_x (Toolkit.Statements.Helpers.integrationRec_v "n"))))))]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  independent := ["c", "d", "e", "n", "p"]; priority := 350
  description := "Integration by parts of log(c (d + e x^n)^p)"
  provenance := Toolkit.Statements.Helpers.integrationRec_migrated s!"{Helpers.logBin}:1" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#1"

/-- `Int[(f x)^m (a + b Log[c (d + e x^n)^p]), x]`, by parts, for `m ≠ -1`. -/
def rule10_powerLogBinomial : CRule where
  id := "integration.power_log_binomial"; legacyId := some s!"{Helpers.logBin}:7"
  shape := .antiderivRec; x := "x"
  body := Toolkit.Statements.Helpers.integrationRec_mul (.pow (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "f") Toolkit.Statements.Helpers.integrationRec_x) (Toolkit.Statements.Helpers.integrationRec_v "m")) (Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "a") (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "b") Helpers.logBinExpr))
  result := Toolkit.Statements.Helpers.integrationRec_add
    (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_mul (.pow (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "f") Toolkit.Statements.Helpers.integrationRec_x) (Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "m") (.int 1))) (Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "a") (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "b") Helpers.logBinExpr)))
      (Toolkit.Statements.Helpers.integrationRec_inv (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "f") (Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "m") (.int 1)))))
    (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_mul (.int (-1)) (Toolkit.Statements.Helpers.integrationRec_v "b")) (Toolkit.Statements.Helpers.integrationRec_v "e")) (Toolkit.Statements.Helpers.integrationRec_v "n")) (Toolkit.Statements.Helpers.integrationRec_v "p"))
      (Toolkit.Statements.Helpers.integrationRec_inv (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "f") (Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "m") (.int 1))))) (Toolkit.Statements.Helpers.integrationRec_v "I1"))
  integrals := [("I1", Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_mul (.pow Toolkit.Statements.Helpers.integrationRec_x (Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "n") (Toolkit.Statements.Helpers.integrationRec_mul (.int (-1)) (.int 1))))
    (.pow (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "f") Toolkit.Statements.Helpers.integrationRec_x) (Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "m") (.int 1)))) (Toolkit.Statements.Helpers.integrationRec_inv (Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "d") (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "e") (.pow Toolkit.Statements.Helpers.integrationRec_x (Toolkit.Statements.Helpers.integrationRec_v "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]; conditions := [.ne (Toolkit.Statements.Helpers.integrationRec_v "m") (.int (-1)),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 470
  description := "Integration by parts of (f x)^m (a + b log(c (d + e x^n)^p))"
  provenance := Toolkit.Statements.Helpers.integrationRec_migrated s!"{Helpers.logBin}:7" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#7"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.4 #3 -/
def rule4_listRule3 : CRule where
  id := "integration.rubi_3_4_r3"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:3"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q"))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.var "q")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.int (.var "q"),
    .gt (.var "q") (.int 0),
    .or (.eq (.var "q") (.int 1)) (.int (.var "n")),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))]
  priority := 18300
  description := "RUBI 3.4 #3"
  provenance := Toolkit.Statements.Helpers.integrationRec192_migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:3" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#3"

/-- The heads `rule4_listRule3` uses, with their registered meanings. -/
noncomputable def rule4_listRule3.heads : List OSR.HeadSem := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.4 #28 -/
def rule39 : CRule where
  id := "integration.rubi_3_4_r28"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:28"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n")))) (.var "p")))))) (.var "q"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "g") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))]
  substs := [("I1", (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "q"]
  conditions := [.int (.var "q"),
    .gt (.var "q") (.int 0),
    .or (.eq (.var "q") (.int 1)) (.int (.var "n")),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19002
  description := "RUBI 3.4 #28"
  provenance := Toolkit.Statements.Helpers.integrationRec194_migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:28" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#28"

end

section
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology

/-- integration.log_power_log_binomial_over_x -/
def rule37_logPowerLogBinomialOverX : CRule where
  id := "integration.log_power_log_binomial_over_x"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "q")))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p"))))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "q")))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p"))))))) (.pow (.app2 .mul (.var "q") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "q") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "q")))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p", "q"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "f") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 560
  description := "integration.log_power_log_binomial_over_x"
  provenance := Toolkit.Statements.Helpers.integrationRec2_migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:27" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#27"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.4 #2 -/
def rule3 : CRule where
  id := "integration.rubi_3_4_r2"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (-1))))) (.var "p")))))) (.var "q"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (-1))))) (.var "p")))))) (.var "q"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "p")) (.var "q")) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (-1))))) (.var "p")))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.int (.var "q"),
    .gt (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (-1))))) (.var "p")))]
  priority := 1020
  description := "RUBI 3.4 #2"
  provenance := Toolkit.Statements.Helpers.integrationRec3_migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:2" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#2"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := []

/-- RUBI 3.4 #9 -/
def rule12_listRule9 : CRule where
  id := "integration.rubi_3_4_r9"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.var "q")) (.pow (.app2 .mul (.pow (.var "f") (.var "n")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "n", "q"]
  conditions := [.int (.var "q"),
    .gt (.var "q") (.int 1),
    .int (.var "n"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))]
  priority := 1030
  description := "RUBI 3.4 #9"
  provenance := Toolkit.Statements.Helpers.integrationRec3_migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:9" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#9"

/-- The heads `rule12_listRule9` uses, with their registered meanings. -/
noncomputable def rule12_listRule9.heads : List OSR.HeadSem := []

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 3.4 #4 -/
def rule7 : CRule where
  id := "integration.rubi_3_4_r4"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))]
  independent := ["a", "b", "c", "d", "e", "n", "p", "q"]
  priority := 203685
  description := "RUBI 3.4 #4"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:4" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#4"

/-- RUBI 3.4 #6 -/
def rule9 : CRule where
  id := "integration.rubi_3_4_r6"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "p")))))) (.var "q"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .or (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0)) (.int (.var "q")),
    .or (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0)) (.gt (.var "q") (.int 0)),
    .or (.or (.or (.or (.ne (.var "q") (.int 1)) (.nint (.var "n"))) (.ge (.var "n") (.int 0))) (.nint (.var "m"))) (.ge (.int 0) (.var "m")),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203687
  description := "RUBI 3.4 #6"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:6" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#6"

/-- RUBI 3.4 #8 -/
def rule11 : CRule where
  id := "integration.rubi_3_4_r8"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q"))))]
  independent := ["f", "m", "a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .or (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0)) (.int (.var "q")),
    .or (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0)) (.gt (.var "q") (.int 0)),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203689
  description := "RUBI 3.4 #8"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:8" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#8"

/-- RUBI 3.4 #10 -/
def rule14 : CRule where
  id := "integration.rubi_3_4_r10"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q"))))]
  independent := ["f", "m", "a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.rat (.var "n"),
    .nint (.var "n"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203692
  description := "RUBI 3.4 #10"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:10" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#10"

/-- RUBI 3.4 #11 -/
def rule15 : CRule where
  id := "integration.rubi_3_4_r11"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q"))))]
  independent := ["f", "m", "a", "b", "c", "d", "e", "n", "p", "q"]
  priority := 203693
  description := "RUBI 3.4 #11"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:11" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#11"

/-- RUBI 3.4 #13 -/
def rule17 : CRule where
  id := "integration.rubi_3_4_r13"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p"))))))) (.pow (.var "g") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.var "g") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n", "p", "f", "g"]
  conditions := [.rat (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "g") (.int 0)]
  priority := 203695
  description := "RUBI 3.4 #13"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:13" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#13"

/-- RUBI 3.4 #14 -/
def rule18 : CRule where
  id := "integration.rubi_3_4_r14"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "r")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "r") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p"))))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "r") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "r") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "r") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["f", "g", "r", "a", "b", "c", "d", "e", "n", "p"]
  conditions := [.or (.int (.var "r")) (.rat (.var "n")),
    .or (.gt (.var "r") (.int 0)) (.rat (.var "n")),
    .ne (.var "r") (.int (-1)),
    .ne (.var "g") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))]
  priority := 203696
  description := "RUBI 3.4 #14"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:14" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#14"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := []

/-- RUBI 3.4 #15 -/
def rule19 : CRule where
  id := "integration.rubi_3_4_r15"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q"))))]
  independent := ["f", "g", "r", "a", "b", "c", "d", "e", "n", "p", "q"]
  priority := 203697
  description := "RUBI 3.4 #15"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:15" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#15"

/-- RUBI 3.4 #17 -/
def rule21 : CRule where
  id := "integration.rubi_3_4_r17"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")) (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "r")))))]
  independent := ["m", "f", "g", "r", "a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.int (.var "m"),
    .int (.var "r")]
  priority := 203699
  description := "RUBI 3.4 #17"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:17" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#17"

/-- RUBI 3.4 #18 -/
def rule23 : CRule where
  id := "integration.rubi_3_4_r18"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q"))))]
  independent := ["h", "m", "f", "g", "r", "a", "b", "c", "d", "e", "n", "p", "q"]
  priority := 203701
  description := "RUBI 3.4 #18"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:18" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#18"

/-- RUBI 3.4 #20 -/
def rule28 : CRule where
  id := "integration.rubi_3_4_r20"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "s")))) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "s")))) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q"))))]
  independent := ["f", "g", "s", "r", "a", "b", "c", "d", "e", "n", "p", "q"]
  priority := 203706
  description := "RUBI 3.4 #20"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:20" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#20"

/-- RUBI 3.4 #22 -/
def rule30 : CRule where
  id := "integration.rubi_3_4_r22"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:22"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "s")))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.app2 .mul (.var "s") (.pow (.var "n") (.int (-1))))))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "p")))))) (.var "q"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "f", "g", "s", "r", "a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.int (.var "r"),
    .int (.app2 .mul (.var "s") (.pow (.var "n") (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .or (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0)) (.int (.var "q")),
    .or (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0)) (.gt (.var "q") (.int 0)),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "s") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203708
  description := "RUBI 3.4 #22"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:22" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#22"

/-- RUBI 3.4 #23 -/
def rule31 : CRule where
  id := "integration.rubi_3_4_r23"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "s")))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")) (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "s")))) (.var "r")))))]
  independent := ["m", "f", "g", "s", "r", "a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.int (.var "q"),
    .gt (.var "q") (.int 0),
    .int (.var "m"),
    .int (.var "r"),
    .int (.var "s")]
  priority := 203709
  description := "RUBI 3.4 #23"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:23" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#23"

/-- RUBI 3.4 #24 -/
def rule33 : CRule where
  id := "integration.rubi_3_4_r24"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:24"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "s")))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.app2 .mul (.var "s") (.pow (.var "n") (.int (-1))))))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "p")))))) (.var "q"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "f", "g", "s", "r", "a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.rat (.var "n"),
    .nint (.var "n"),
    .int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .int (.app2 .mul (.var "s") (.pow (.var "n") (.int (-1)))),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "s") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203710
  description := "RUBI 3.4 #24"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:24" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#24"

/-- RUBI 3.4 #25 -/
def rule35 : CRule where
  id := "integration.rubi_3_4_r25"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "s")))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "s")))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q"))))]
  independent := ["h", "m", "f", "g", "s", "r", "a", "b", "c", "d", "e", "n", "p", "q"]
  priority := 203712
  description := "RUBI 3.4 #25"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:25" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#25"

/-- RUBI 3.4 #29 -/
def rule40 : CRule where
  id := "integration.rubi_3_4_r29"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:29"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n")))) (.var "p")))))) (.var "q"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n")))) (.var "p")))))) (.var "q")))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "q"]
  priority := 203717
  description := "RUBI 3.4 #29"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:29" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#29"

end

end OSR.Rubi.S3_4
