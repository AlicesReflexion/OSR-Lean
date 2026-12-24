module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_3

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

def rule2_weight : CRule where
  id := "integration.rubi_3_3_r2_weight"
  legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:2"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul (.pow (Toolkit.Statements.linearParts_affine "f" "g") (.var "q")) (Toolkit.Statements.logPower (Toolkit.Statements.linearParts_affine "d" "e"))
  result := .app2 .mul (.pow (Toolkit.Statements.ratio "e" "g") (.var "q")) (.var "I1")
  integrals := [("I1", .app2 .mul (.pow (Toolkit.Statements.linearParts_affine "d" "e") (.var "q")) (Toolkit.Statements.logPower (Toolkit.Statements.linearParts_affine "d" "e")))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 19645
  description := "RUBI 3.3 #2: extract the proportionality constant without dividing by d"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:2"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#2"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule6 : CRule where
  id := "integration.release4173_3_3_r6"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:6"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.var "g") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.pow (.var "g") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "g") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1)))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n"]
  priority := 2924
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#6", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := []

def rule7 : CRule where
  id := "integration.release4173_3_3_r7"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:7"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.int (1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.int (1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (0)), .ne (.var "q") (.int (-1)),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "q"]
  priority := 2925
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#7", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule8 : CRule where
  id := "integration.release4173_3_3_r8"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:8"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.var "g") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.var "p")) (.pow (.var "g") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "g") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1)))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p"]
  priority := 2926
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#8", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := []

def rule12 : CRule where
  id := "integration.release4173_3_3_r12"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:12"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "q") (.int (1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.int (1)))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.int (1))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (0)), .gt (.int (-1)) (.var "p"), .gt (.var "q") (.int (0)),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "q"]
  priority := 2930
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#12", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule25 : CRule where
  id := "integration.release4173_3_3_r25"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:25"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "r")) (.app2 .add (.var "q") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "r")) (.app2 .add (.var "q") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int (1)))), .ne (.var "q") (.int (-1)), .int (.var "p"), .gt (.var "p") (.int (0)),
    .ne (.var "m") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p", "q", "r"]
  priority := 2943
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#25", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule34 : CRule where
  id := "integration.release4173_3_3_r34"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:34"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "m")) (.var "n")) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  offCutComplex := [(.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 2952
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#34", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rule34` uses, with their registered meanings. -/
noncomputable def rule34.heads : List OSR.HeadSem := []

def rule38 : CRule where
  id := "integration.release4173_3_3_r38"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:38"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int (1)))) (.int (-1)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "m") (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int (1))))) (.pow (.app2 .add (.var "q") (.int (1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int (1))))) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "m")) (.var "n")) (.pow (.app2 .mul (.var "g") (.pow (.app2 .add (.var "q") (.int (1))) (.int (2)))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int (1)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int (1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int (1)))) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "q"]
  priority := 2956
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#38", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule44 : CRule where
  id := "integration.release4173_3_3_r44"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:44"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.var "a") (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "g")) (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "g") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n"]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 2961
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#44", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rule44` uses, with their registered meanings. -/
noncomputable def rule44.heads : List OSR.HeadSem := []

def rule45 : CRule where
  id := "integration.release4173_3_3_r45"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:45"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m"))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "j")) (.var "m")) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.var "p")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m"))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "m") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "m", "n", "p"]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))), (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m")))]
  priority := 2962
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#45", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rule45` uses, with their registered meanings. -/
noncomputable def rule45.heads : List OSR.HeadSem := []

def rule49 : CRule where
  id := "integration.release4173_3_3_r49"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:49"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .add (.var "m") (.int (1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.pow (.app2 .add (.var "m") (.int (1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.var "a") (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "g")) (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "g") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n"]
  priority := 2966
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#49", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule55 : CRule where
  id := "integration.release4173_3_3_r55"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:55"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "r") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m"))))))) (.pow (.app2 .add (.var "r") (.int (1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "j")) (.var "m")) (.pow (.app2 .add (.var "r") (.int (1))) (.int (-1)))) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .add (.var "r") (.int (1))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "r") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "r") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m"))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .int (.var "r"), .or (.eq (.var "p") (.int (1))) (.gt (.var "r") (.int (0))), .ne (.var "r") (.int (-1)),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "m") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "m", "n", "p", "r"]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))), (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m")))]
  priority := 2972
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#55", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rule55` uses, with their registered meanings. -/
noncomputable def rule55.heads : List OSR.HeadSem := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule25_listRule22 : CRule where
  id := "integration.rubi_3_3_r22"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "r")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "r")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "q", "r", "p"]
  conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "q") (.int (-1)),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 3810
  description := "RUBI 3.3 #22"
  provenance := Toolkit.Statements.Helpers.integrationRec14_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:22" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#22"

/-- The heads `rule25_listRule22` uses, with their registered meanings. -/
noncomputable def rule25_listRule22.heads : List OSR.HeadSem := []

def rule50 : CRule where
  id := "integration.rubi_3_3_r40"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m"))))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "g")) (.var "m")) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "j")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.var "x")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m"))))))) (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "i")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "j"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "m") (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))), (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m")))]
  priority := 3820
  description := "RUBI 3.3 #40"
  provenance := Toolkit.Statements.Helpers.integrationRec14_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:40" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#40"

/-- The heads `rule50` uses, with their registered meanings. -/
noncomputable def rule50.heads : List OSR.HeadSem := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.3 #9 -/
def rule9 : CRule where
  id := "integration.rubi_3_3_r9"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")) (.pow (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 11896
  description := "RUBI 3.3 #9"
  provenance := Toolkit.Statements.Helpers.integrationRec161_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:9" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#9"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.3 #17 -/
def rule19 : CRule where
  id := "integration.rubi_3_3_r17"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "f1") (.app2 .mul (.var "g1") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "f2") (.app2 .mul (.var "g2") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "g1") (.var "g2")) (.pow (.app2 .mul (.var "f1") (.var "f2")) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "f1") (.app2 .mul (.var "g1") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "f2") (.app2 .mul (.var "g2") (.var "x"))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "g1") (.var "g2")) (.pow (.app2 .mul (.var "f1") (.var "f2")) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f1", "g1", "f2", "g2", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "f2") (.var "g1")) (.app2 .mul (.var "f1") (.var "g2"))) (.int 0),
    .ne (.var "f1") (.int 0),
    .ne (.var "g1") (.int 0),
    .ne (.var "f2") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "g1") (.var "g2")) (.pow (.app2 .mul (.var "f1") (.var "f2")) (.int (-1)))) (.pow (.var "x") (.int 2))))]
  priority := 11972
  description := "RUBI 3.3 #17"
  provenance := Toolkit.Statements.Helpers.integrationRec166_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:17" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#17"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.3 #21 -/
def rule24 : CRule where
  id := "integration.power_inverse_linear_log_linear"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int (-1))))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "f") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p", "q"]
  conditions := [.eq (.var "m") (.var "q"),
    .int (.var "q")]
  priority := 3740
  description := "RUBI 3.3 #21"
  provenance := Toolkit.Statements.Helpers.integrationRec18_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:21" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#21"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.3 #1 -/
def rule1 : CRule where
  id := "integration.rubi_3_3_r1"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19003
  description := "RUBI 3.3 #1"
  provenance := Toolkit.Statements.Helpers.integrationRec194_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:1" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#1"

/-- RUBI 3.3 #33 -/
def rule43 : CRule where
  id := "integration.rubi_3_3_r33"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:33"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "m")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19004
  description := "RUBI 3.3 #33"
  provenance := Toolkit.Statements.Helpers.integrationRec194_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:33" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#33"

/-- RUBI 3.3 #20 -/
def rule23 : CRule where
  id := "integration.rubi_3_3_r20"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:20"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x"))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "x")) (.pow (.var "e") (.int (-1)))) (.var "q")) (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "i"))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "i") (.var "x")) (.pow (.var "e") (.int (-1))))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "n", "p", "q", "r"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .or (.int (.var "p")) (.int (.var "r")),
    .or (.int (.var "p")) (.gt (.var "r") (.int 0)),
    .or (.gt (.var "p") (.int 0)) (.int (.var "r")),
    .or (.gt (.var "p") (.int 0)) (.gt (.var "r") (.int 0)),
    .int (.app2 .mul (.int 2) (.var "r")),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "i") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19069
  description := "RUBI 3.3 #20"
  provenance := Toolkit.Statements.Helpers.integrationRec194_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:20" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#20"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.3 #14 -/
def rule14 : CRule where
  id := "integration.rubi_3_3_r14"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:14"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "g") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "x"))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["c", "d", "e", "f", "g"]
  conditions := [.eq (.var "c") (.app2 .mul (.int 2) (.var "d")),
    .eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.var "f")) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "g"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0)]
  priority := 19324
  description := "RUBI 3.3 #14"
  provenance := Toolkit.Statements.Helpers.integrationRec195_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:14" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#14"

/-- RUBI 3.3 #46 -/
def rule56 : CRule where
  id := "integration.rubi_3_3_r46"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:46"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "k") (.app2 .mul (.var "l") (.var "x"))) (.var "r")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m")))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "l") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "r")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "e") (.var "k")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "l")))) (.pow (.var "l") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "l") (.int (-1))))) (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "j") (.var "k")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "i")) (.var "l")))) (.pow (.var "l") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "j") (.var "x")) (.pow (.var "l") (.int (-1))))) (.var "m"))))))))]
  substs := [("I1", (.app2 .add (.var "k") (.app2 .mul (.var "l") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "r"]
  conditions := [.int (.var "r"),
    .ne (.var "k") (.int 0),
    .ne (.var "l") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 19391
  description := "RUBI 3.3 #46"
  provenance := Toolkit.Statements.Helpers.integrationRec195_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:46" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#46"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.3 #2 -/
def rule2 : CRule where
  id := "integration.rubi_3_3_r2"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19645
  description := "RUBI 3.3 #2"
  provenance := Toolkit.Statements.Helpers.integrationRec196_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:2" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#2"

/-- RUBI 3.3 #37 -/
def rule47 : CRule where
  id := "integration.rubi_3_3_r37"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:37"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "k") (.app2 .mul (.var "l") (.var "x"))) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m")))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "k") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "i")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "j"))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "j") (.var "x")) (.pow (.var "e") (.int (-1))))) (.var "m"))))))))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "n", "p", "r", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "k")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "l"))) (.int 0),
    .ne (.var "l") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 19646
  description := "RUBI 3.3 #37"
  provenance := Toolkit.Statements.Helpers.integrationRec196_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:37" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#37"

end

section
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology

/-- integration.linear_power_log_linear -/
def rule7_linearPowerLogLinear : CRule where
  id := "integration.linear_power_log_linear"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.var "q") (.int (-1)),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 530
  description := "integration.linear_power_log_linear"
  provenance := Toolkit.Statements.Helpers.integrationRec2_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:7" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#7"

/-- The heads `rule7_linearPowerLogLinear` uses, with their registered meanings. -/
noncomputable def rule7_linearPowerLogLinear.heads : List OSR.HeadSem := []

/-- integration.power_log_monomial_log_linear -/
def rule38_powerLogMonomialLogLinear : CRule where
  id := "integration.power_log_monomial_log_linear"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "m") (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "q") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int 1)))) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "m")) (.var "n")) (.pow (.app2 .mul (.var "g") (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int 1))) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))), (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))]
  priority := 540
  description := "integration.power_log_monomial_log_linear"
  provenance := Toolkit.Statements.Helpers.integrationRec2_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:30" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#30"

/-- The heads `rule38_powerLogMonomialLogLinear` uses, with their registered meanings. -/
noncomputable def rule38_powerLogMonomialLogLinear.heads : List OSR.HeadSem := []

/-- integration.log_monomial_log_linear_over_x -/
def rule37_logMonomialLogLinearOverX : CRule where
  id := "integration.log_monomial_log_linear_over_x"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .mul (.int 2) (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.pow (.app2 .mul (.int 2) (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int 2)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))), (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))]
  priority := 550
  description := "integration.log_monomial_log_linear_over_x"
  provenance := Toolkit.Statements.Helpers.integrationRec2_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:29" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#29"

/-- The heads `rule37_logMonomialLogLinearOverX` uses, with their registered meanings. -/
noncomputable def rule37_logMonomialLogLinearOverX.heads : List OSR.HeadSem := []

/-- integration.power_two_log_linear -/
def rule49_powerTwoLogLinear : CRule where
  id := "integration.power_two_log_linear"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.var "a") (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "g")) (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "g") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 570
  description := "integration.power_two_log_linear"
  provenance := Toolkit.Statements.Helpers.integrationRec2_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:39" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#39"

/-- The heads `rule49_powerTwoLogLinear` uses, with their registered meanings. -/
noncomputable def rule49_powerTwoLogLinear.heads : List OSR.HeadSem := []

/-- integration.two_log_linear -/
def rule44_twoLogLinear : CRule where
  id := "integration.two_log_linear"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "n")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.var "a") (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "g")) (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "g") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 580
  description := "integration.two_log_linear"
  provenance := Toolkit.Statements.Helpers.integrationRec2_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:34" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#34"

/-- The heads `rule44_twoLogLinear` uses, with their registered meanings. -/
noncomputable def rule44_twoLogLinear.heads : List OSR.HeadSem := []

/-- integration.two_log_linear_over_x -/
def rule48 : CRule where
  id := "integration.two_log_linear_over_x"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "n")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.var "x")) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.var "a") (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "g")) (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 590
  description := "integration.two_log_linear_over_x"
  provenance := Toolkit.Statements.Helpers.integrationRec2_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:38" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#38"

/-- The heads `rule48` uses, with their registered meanings. -/
noncomputable def rule48.heads : List OSR.HeadSem := []

/-- integration.log_monomial_log_linear -/
def rule34_logMonomialLogLinear : CRule where
  id := "integration.log_monomial_log_linear"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "m")) (.var "n")) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 600
  description := "integration.log_monomial_log_linear"
  provenance := Toolkit.Statements.Helpers.integrationRec2_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:27" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#27"

/-- The heads `rule34_logMonomialLogLinear` uses, with their registered meanings. -/
noncomputable def rule34_logMonomialLogLinear.heads : List OSR.HeadSem := []

/-- integration.log_linear_over_linear -/
def rule6_logLinearOverLinear : CRule where
  id := "integration.log_linear_over_linear"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.var "g") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.pow (.var "g") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "g") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1)))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 650
  description := "integration.log_linear_over_linear"
  provenance := Toolkit.Statements.Helpers.integrationRec2_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:6" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#6"

/-- The heads `rule6_logLinearOverLinear` uses, with their registered meanings. -/
noncomputable def rule6_logLinearOverLinear.heads : List OSR.HeadSem := []

/-- integration.log_linear_power_over_linear -/
def rule8_logLinearPowerOverLinear : CRule where
  id := "integration.log_linear_power_over_linear"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.var "g") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.var "g") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "g") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1)))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 660
  description := "integration.log_linear_power_over_linear"
  provenance := Toolkit.Statements.Helpers.integrationRec2_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:8" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#8"

/-- The heads `rule8_logLinearPowerOverLinear` uses, with their registered meanings. -/
noncomputable def rule8_logLinearPowerOverLinear.heads : List OSR.HeadSem := []

/-- Split f + g log(h (i + j x)^m) under the integral -/
def rule54 : CRule where
  id := "integration.split_log_linear_factor"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m"))))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "f") (.var "I1")) (.app2 .mul (.var "g") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "m", "n"]
  conditions := []
  priority := 700
  description := "Split f + g log(h (i + j x)^m) under the integral"
  provenance := Toolkit.Statements.Helpers.integrationRec2_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:44" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#44"

/-- Split log(c (d + e x)) for c d > 0 -/
def rule4 : CRule where
  id := "integration.log_linear_over_x_split"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.var "d"))))) (.app1 .ln (.var "x"))) (.app2 .mul (.var "b") (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1)))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.gt (.app2 .mul (.var "c") (.var "d")) (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 720
  description := "Split log(c (d + e x)) for c d > 0"
  provenance := Toolkit.Statements.Helpers.integrationRec2_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:4" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#4"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- log(c/(d + e x)) = log(c/(2 d)) + log(2 d/(d + e x)) over f + g x² -/
def rule15 : CRule where
  id := "integration.log_quotient_split"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1))))))) (.var "I1")) (.app2 .mul (.var "b") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.var "f")) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "g"))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.int 0)]
  priority := 4300
  description := "log(c/(d + e x)) = log(c/(2 d)) + log(2 d/(d + e x)) over f + g x²"
  provenance := Toolkit.Statements.Helpers.integrationRec23_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:15" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#15"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.3 #31 -/
def rule39 : CRule where
  id := "integration.rubi_3_3_r31"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.int 2) (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.int 2) (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 1000
  description := "RUBI 3.3 #31"
  provenance := Toolkit.Statements.Helpers.integrationRec3_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:31" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#31"

/-- The heads `rule39` uses, with their registered meanings. -/
noncomputable def rule39.heads : List OSR.HeadSem := []

/-- RUBI 3.3 #35 -/
def rule45_listRule35 : CRule where
  id := "integration.rubi_3_3_r35"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "j")) (.var "m")) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m"))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "m") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))), (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m")))]
  priority := 1010
  description := "RUBI 3.3 #35"
  provenance := Toolkit.Statements.Helpers.integrationRec3_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:35" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#35"

/-- The heads `rule45_listRule35` uses, with their registered meanings. -/
noncomputable def rule45_listRule35.heads : List OSR.HeadSem := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.3 #12 -/
def rule12_listRule12 : CRule where
  id := "integration.rubi_3_3_r12"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.int 1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "q") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 2100
  description := "RUBI 3.3 #12"
  provenance := Toolkit.Statements.Helpers.integrationRec6_migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:12" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#12"

/-- The heads `rule12_listRule12` uses, with their registered meanings. -/
noncomputable def rule12_listRule12.heads : List OSR.HeadSem := []

end

section
open Calculus

/-- RUBI 3.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 5 (OSR legacy ID). -/
def rule5_source : CRule where
  id := "integration.source_3_3_r5"
  legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:5"
  x := "x"
  shape := .antiderivSubst
  body := (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (.app1 .ln (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "d") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_v "x"))))))) (Toolkit.Statements.Helpers.integrationRecovered_pow
    (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "g") (Toolkit.Statements.Helpers.integrationRecovered_v "x"))) (Toolkit.Statements.Helpers.integrationRecovered_z (-1))))
  result := (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 1) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_v "g") (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))) (Toolkit.Statements.Helpers.integrationRecovered_v "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (.app1 .ln (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_z 1) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "c")
    (Toolkit.Statements.Helpers.integrationRecovered_v "e")) (Toolkit.Statements.Helpers.integrationRecovered_v "x")) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_v "g") (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))))))) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_v "x") (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))))]
  substs := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "g") (Toolkit.Statements.Helpers.integrationRecovered_v "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [(.ne (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_v "f")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "d")) (Toolkit.Statements.Helpers.integrationRecovered_v "g"))) (Toolkit.Statements.Helpers.integrationRecovered_z 0)), (.eq (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v
    "g") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_v "f")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "d")) (Toolkit.Statements.Helpers.integrationRecovered_v "g"))))) (Toolkit.Statements.Helpers.integrationRecovered_z 0))]
  priority := 102902
  description := "RUBI 3.3, source rule 5 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:5"
    "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#5" "4.16.1"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 3.3 #10 -/
def rule10 : CRule where
  id := "integration.rubi_3_3_r10"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["f", "g", "q", "a", "b", "c", "d", "e", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "q") (.int (-1)),
    .int (.app2 .mul (.int 2) (.var "p")),
    .int (.app2 .mul (.int 2) (.var "q")),
    .or (.or (.nint (.var "q")) (.ge (.int 0) (.var "q"))) (.eq (.var "p") (.int 2)),
    .or (.or (.nint (.var "q")) (.ge (.int 0) (.var "q"))) (.ne (.var "q") (.int 1)),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 203624
  description := "RUBI 3.3 #10"
  provenance := migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:10" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#10"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := []

/-- RUBI 3.3 #11 -/
def rule11 : CRule where
  id := "integration.rubi_3_3_r11"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int (-1)))))]
  independent := ["f", "g", "q", "a", "b", "c", "d", "e", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 203625
  description := "RUBI 3.3 #11"
  provenance := migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:11" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#11"

/-- RUBI 3.3 #13 -/
def rule13 : CRule where
  id := "integration.rubi_3_3_r13"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))))]
  independent := ["f", "g", "q", "a", "b", "c", "d", "e", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 203627
  description := "RUBI 3.3 #13"
  provenance := migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:13" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#13"

/-- RUBI 3.3 #18 -/
def rule21 : CRule where
  id := "integration.rubi_3_3_r18"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q"))))]
  independent := ["f", "g", "r", "q", "a", "b", "c", "d", "e", "n", "p"]
  conditions := []
  priority := 203635
  description := "RUBI 3.3 #18"
  provenance := migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:18" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#18"

/-- RUBI 3.3 #19 -/
def rule22 : CRule where
  id := "integration.rubi_3_3_r19"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .ln (.app2 .mul (.var "c") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .mul (.var "c") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1))))))]
  independent := ["m", "c", "d", "e", "f", "g"]
  conditions := []
  priority := 203636
  description := "RUBI 3.3 #19"
  provenance := migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:19" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#19"

/-- RUBI 3.3 #23 -/
def rule28 : CRule where
  id := "integration.rubi_3_3_r23"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")) (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q")))))]
  independent := ["h", "m", "f", "g", "r", "q", "a", "b", "c", "d", "e", "n", "p"]
  conditions := []
  priority := 203642
  description := "RUBI 3.3 #23"
  provenance := migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:23" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#23"

/-- RUBI 3.3 #28 -/
def rule36 : CRule where
  id := "integration.rubi_3_3_r28"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))))]
  independent := ["f", "m", "a", "b", "c", "d", "e", "n", "p"]
  priority := 203650
  description := "RUBI 3.3 #28"
  provenance := migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:28" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#28"

/-- RUBI 3.3 #32 -/
def rule42 : CRule where
  id := "integration.rubi_3_3_r32"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))))]
  independent := ["g", "q", "f", "m", "a", "b", "c", "d", "e", "n", "p"]
  priority := 203655
  description := "RUBI 3.3 #32"
  provenance := migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:32" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#32"

/-- RUBI 3.3 #36 -/
def rule46 : CRule where
  id := "integration.rubi_3_3_r36"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m")))))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m")))))) (.var "q"))))]
  independent := ["a", "b", "c", "d", "e", "n", "p", "f", "g", "h", "i", "j", "m", "q"]
  priority := 203659
  description := "RUBI 3.3 #36"
  provenance := migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:36" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#36"

/-- RUBI 3.3 #47 -/
def rule57 : CRule where
  id := "integration.rubi_3_3_r47"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "k") (.app2 .mul (.var "l") (.var "x"))) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m")))))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "k") (.app2 .mul (.var "l") (.var "x"))) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m")))))) (.var "q"))))]
  independent := ["k", "l", "r", "a", "b", "c", "d", "e", "n", "p", "f", "g", "h", "i", "j", "m", "q"]
  priority := 203670
  description := "RUBI 3.3 #47"
  provenance := migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:47" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#47"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 3.3 #42 -/
def rule52 : CRule where
  id := "integration.rubi_3_3_r42"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.app1 .ln (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))))) (.pow (.var "x") (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.app1 .ln (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["v0", "v1", "w0", "w1"]
  conditions := [.ne (.var "v1") (.int 0),
    .ne (.var "w1") (.int 0)]
  priority := 203665
  description := "RUBI 3.3 #42"
  provenance := migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:42" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#42"

end

end OSR.Rubi.S3_3
