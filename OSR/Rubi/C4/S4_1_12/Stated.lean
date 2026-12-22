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

/-! # Rubi section 4.1.12: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_12

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule36 : CRule where
  id := "integration.release4173_4_1_12_r36"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:36"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1))))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "n")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1)))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))))]
  conditions := [.int (.var "n"), .gt (.var "n") (.int (0)), .gt (.app2 .add (.var "m") (.int (1))) (.var "n"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0)]
  independent := ["c", "d", "e", "m", "n"]
  priority := 3957
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#36", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule47 : CRule where
  id := "integration.release4173_4_1_12_r47"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:47"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "n"))) (.int (1))))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.pow (.var "n") (.int (2)))) (.pow (.var "p") (.int (2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1))))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))) (.pow (.var "p") (.int (-1)))) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "n"))) (.int (1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.pow (.var "n") (.int (2)))) (.pow (.var "p") (.int (2)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (2))))))), ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "n")))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))))]
  conditions := [.gt (.var "p") (.int (1)), .int (.var "n"), .gt (.var "n") (.int (0)), .int (.var "m"), .gt (.var "m") (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.app2 .mul (.int (-1)) (.int (1)))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "m", "n", "p"]
  priority := 3968
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#47", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule48 : CRule where
  id := "integration.release4173_4_1_12_r48"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m:48"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "n"))) (.int (1))))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.pow (.var "n") (.int (2)))) (.pow (.var "p") (.int (2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1)))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))) (.pow (.var "p") (.int (-1)))) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "n"))) (.int (1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.pow (.var "n") (.int (2)))) (.pow (.var "p") (.int (2)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (2))))))), ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "n")))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))))]
  conditions := [.gt (.var "p") (.int (1)), .int (.var "n"), .gt (.var "n") (.int (0)), .int (.var "m"), .gt (.var "m") (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.app2 .mul (.int (-1)) (.int (1)))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "m", "n", "p"]
  priority := 3969
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#48", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open Calculus

/-- RUBI 4.1.12, Toolkit.Statements.Helpers.integrationBounds_source rule 55 (OSR legacy ID). -/
def rule59_source : CRule where
  id := "integration.source_4_1_12_r55"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:55"
  x := "x"
  shape := .antiderivSubst
  body := (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_v "x") (Toolkit.Statements.Helpers.integrationBounds_v "m")) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "a") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "b") (.app1 .sin (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "c") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "d") (Toolkit.Statements.Helpers.integrationBounds_pow
    (Toolkit.Statements.Helpers.integrationBounds_v "x") (Toolkit.Statements.Helpers.integrationBounds_v "n"))))))) (Toolkit.Statements.Helpers.integrationBounds_v "p")))
  result := (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "a") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "b") (.app1 .sin (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "c") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "d")
    (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_v "x") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "n")))))))) (Toolkit.Statements.Helpers.integrationBounds_v "p")) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_v "x") (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 2))) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))))]
  substs := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 1) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_v "x") (Toolkit.Statements.Helpers.integrationBounds_z (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  conditions := [(Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "p")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "p") (Toolkit.Statements.Helpers.integrationBounds_z 0)), (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "n")), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 0) (Toolkit.Statements.Helpers.integrationBounds_v "n")), (Cond.int
    (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.eq (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_z (-2)))]
  priority := 103888
  description := "RUBI 4.1.12, source rule 55 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationBounds_source "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:55"
    "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#55" "4.16.1"

/-- RUBI 4.1.12, Toolkit.Statements.Helpers.integrationBounds_source rule 56 (OSR legacy ID). -/
def rule60_source : CRule where
  id := "integration.source_4_1_12_r56"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:56"
  x := "x"
  shape := .antiderivSubst
  body := (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_v "x") (Toolkit.Statements.Helpers.integrationBounds_v "m")) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "a") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "b") (.app1 .cos (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "c") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "d") (Toolkit.Statements.Helpers.integrationBounds_pow
    (Toolkit.Statements.Helpers.integrationBounds_v "x") (Toolkit.Statements.Helpers.integrationBounds_v "n"))))))) (Toolkit.Statements.Helpers.integrationBounds_v "p")))
  result := (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "a") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "b") (.app1 .cos (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "c") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "d")
    (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_v "x") (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "n")))))))) (Toolkit.Statements.Helpers.integrationBounds_v "p")) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_v "x") (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 2))) (Toolkit.Statements.Helpers.integrationBounds_z (-1)))))]
  substs := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 1) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_v "x") (Toolkit.Statements.Helpers.integrationBounds_z (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  conditions := [(Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "p")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "p") (Toolkit.Statements.Helpers.integrationBounds_z 0)), (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "n")), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 0) (Toolkit.Statements.Helpers.integrationBounds_v "n")), (Cond.int
    (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.eq (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_z (-2)))]
  priority := 103889
  description := "RUBI 4.1.12, source rule 56 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationBounds_source "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:56"
    "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#56" "4.16.1"

end

section
open OSR OSR.Calculus Filter Topology

def Helpers.sine : String := "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p"

def Helpers.sineM : String := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m"

/-- `d (e + f x)^2`. -/
abbrev Helpers.sqArg : Expr := Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "d") (Toolkit.Statements.Helpers.integrationRec_sq (Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "e") (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "f") Toolkit.Statements.Helpers.integrationRec_x)))

/-- `d x^n`. -/
abbrev Helpers.powArg : Expr := Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "d") (.pow Toolkit.Statements.Helpers.integrationRec_x (Toolkit.Statements.Helpers.integrationRec_v "n"))

/-- `Int[Sin[c + d (e + f x)^2], x] := Sin[c] Int[Cos[d (e + f x)^2], x]
+ Cos[c] Int[Sin[d (e + f x)^2], x]`. -/
def rule3 : CRule where
  id := "integration.sin_add_square"; legacyId := some s!"{Helpers.sine}:3"; shape := .antiderivRec
  x := "x"; body := Toolkit.Statements.Helpers.sin (Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "c") Helpers.sqArg)
  result := Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.sin (Toolkit.Statements.Helpers.integrationRec_v "c")) (Toolkit.Statements.Helpers.integrationRec_v "I1")) (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.cos (Toolkit.Statements.Helpers.integrationRec_v "c")) (Toolkit.Statements.Helpers.integrationRec_v "I2"))
  integrals := [("I1", Toolkit.Statements.Helpers.cos Helpers.sqArg), ("I2", Toolkit.Statements.Helpers.sin Helpers.sqArg)]
  independent := ["c", "d", "e", "f"]; priority := 140
  description := "sin(c + u) = sin c cos u + cos c sin u under the integral"
  provenance := Toolkit.Statements.Helpers.integrationRec_migrated s!"{Helpers.sine}:3" s!"{Helpers.sineM}#3"

/-- `Int[Cos[c + d (e + f x)^2], x] := Cos[c] Int[Cos[…], x] - Sin[c] Int[Sin[…], x]`. -/
def rule4 : CRule where
  id := "integration.cos_add_square"; legacyId := some s!"{Helpers.sine}:4"; shape := .antiderivRec
  x := "x"; body := Toolkit.Statements.Helpers.cos (Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "c") Helpers.sqArg)
  result := Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.cos (Toolkit.Statements.Helpers.integrationRec_v "c")) (Toolkit.Statements.Helpers.integrationRec_v "I1")) (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.neg (Toolkit.Statements.Helpers.sin (Toolkit.Statements.Helpers.integrationRec_v "c"))) (Toolkit.Statements.Helpers.integrationRec_v "I2"))
  integrals := [("I1", Toolkit.Statements.Helpers.cos Helpers.sqArg), ("I2", Toolkit.Statements.Helpers.sin Helpers.sqArg)]
  independent := ["c", "d", "e", "f"]; priority := 150
  description := "cos(c + u) = cos c cos u - sin c sin u under the integral"
  provenance := Toolkit.Statements.Helpers.integrationRec_migrated s!"{Helpers.sine}:4" s!"{Helpers.sineM}#4"

/-- `Int[Sin[c + d x^n]/x, x] := Sin[c] Int[Cos[d x^n]/x, x] + Cos[c] Int[Sin[d x^n]/x, x]`. -/
def rule27 : CRule where
  id := "integration.sin_add_power_over_x"; legacyId := some s!"{Helpers.sine}:25"
  shape := .antiderivRec; x := "x"
  body := Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.sin (Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "c") Helpers.powArg)) (Toolkit.Statements.Helpers.integrationRec_inv Toolkit.Statements.Helpers.integrationRec_x)
  result := Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.sin (Toolkit.Statements.Helpers.integrationRec_v "c")) (Toolkit.Statements.Helpers.integrationRec_v "I1")) (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.cos (Toolkit.Statements.Helpers.integrationRec_v "c")) (Toolkit.Statements.Helpers.integrationRec_v "I2"))
  integrals := [("I1", Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.cos Helpers.powArg) (Toolkit.Statements.Helpers.integrationRec_inv Toolkit.Statements.Helpers.integrationRec_x)), ("I2", Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.sin Helpers.powArg) (Toolkit.Statements.Helpers.integrationRec_inv Toolkit.Statements.Helpers.integrationRec_x))]
  independent := ["c", "d", "n"]; priority := 160
  description := "sin(c + d x^n)/x split by the addition formula"
  provenance := Toolkit.Statements.Helpers.integrationRec_migrated s!"{Helpers.sine}:25" s!"{Helpers.sineM}#25"

/-- `Int[Cos[c + d x^n]/x, x] := Cos[c] Int[Cos[d x^n]/x, x] - Sin[c] Int[Sin[d x^n]/x, x]`. -/
def rule28 : CRule where
  id := "integration.cos_add_power_over_x"; legacyId := some s!"{Helpers.sine}:26"
  shape := .antiderivRec; x := "x"
  body := Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.cos (Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "c") Helpers.powArg)) (Toolkit.Statements.Helpers.integrationRec_inv Toolkit.Statements.Helpers.integrationRec_x)
  result := Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.cos (Toolkit.Statements.Helpers.integrationRec_v "c")) (Toolkit.Statements.Helpers.integrationRec_v "I1")) (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.neg (Toolkit.Statements.Helpers.sin (Toolkit.Statements.Helpers.integrationRec_v "c"))) (Toolkit.Statements.Helpers.integrationRec_v "I2"))
  integrals := [("I1", Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.cos Helpers.powArg) (Toolkit.Statements.Helpers.integrationRec_inv Toolkit.Statements.Helpers.integrationRec_x)), ("I2", Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.sin Helpers.powArg) (Toolkit.Statements.Helpers.integrationRec_inv Toolkit.Statements.Helpers.integrationRec_x))]
  independent := ["c", "d", "n"]; priority := 170
  description := "cos(c + d x^n)/x split by the addition formula"
  provenance := Toolkit.Statements.Helpers.integrationRec_migrated s!"{Helpers.sine}:26" s!"{Helpers.sineM}#26"

/-- `a + b x^n/2`. -/
abbrev Helpers.halfArg : Expr := Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "a") (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "b") (.pow Toolkit.Statements.Helpers.integrationRec_x (Toolkit.Statements.Helpers.integrationRec_v "n"))) (Toolkit.Statements.Helpers.integrationRec_inv (.int 2)))

/-- `x^m cos(2 a + b x^n)`. -/
abbrev Helpers.doubleArg : Expr :=
  Toolkit.Statements.Helpers.integrationRec_mul (.pow Toolkit.Statements.Helpers.integrationRec_x (Toolkit.Statements.Helpers.integrationRec_v "m")) (Toolkit.Statements.Helpers.cos (Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_mul (.int 2) (Toolkit.Statements.Helpers.integrationRec_v "a")) (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "b") (.pow Toolkit.Statements.Helpers.integrationRec_x (Toolkit.Statements.Helpers.integrationRec_v "n")))))

/-- `1/2`, as converted: `1 · 2^(-1)`. -/
abbrev Helpers.half : Expr := Toolkit.Statements.Helpers.integrationRec_mul (.int 1) (Toolkit.Statements.Helpers.integrationRec_inv (.int 2))

/-- `Int[x^m Sin[a + b x^n/2]^2, x] := 1/2 Int[x^m, x] - 1/2 Int[x^m Cos[2 a + b x^n], x]`. -/
def rule41 : CRule where
  id := "integration.power_sin_square"; legacyId := some s!"{Helpers.sine}:39"; shape := .antiderivRec
  x := "x"; body := Toolkit.Statements.Helpers.integrationRec_mul (.pow Toolkit.Statements.Helpers.integrationRec_x (Toolkit.Statements.Helpers.integrationRec_v "m")) (Toolkit.Statements.Helpers.integrationRec_sq (Toolkit.Statements.Helpers.sin Helpers.halfArg))
  result := Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_mul Helpers.half (Toolkit.Statements.Helpers.integrationRec_v "I1")) (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_mul (.int (-1)) (.int 1)) (Toolkit.Statements.Helpers.integrationRec_inv (.int 2))) (Toolkit.Statements.Helpers.integrationRec_v "I2"))
  integrals := [("I1", .pow Toolkit.Statements.Helpers.integrationRec_x (Toolkit.Statements.Helpers.integrationRec_v "m")), ("I2", Helpers.doubleArg)]
  independent := ["a", "b", "m", "n"]; priority := 180
  description := "x^m sin(θ)^2 = x^m/2 - x^m cos(2θ)/2 under the integral"
  provenance := Toolkit.Statements.Helpers.integrationRec_migrated s!"{Helpers.sine}:39" s!"{Helpers.sineM}#39"

/-- `Int[x^m Cos[a + b x^n/2]^2, x] := 1/2 Int[x^m, x] + 1/2 Int[x^m Cos[2 a + b x^n], x]`. -/
def rule42 : CRule where
  id := "integration.power_cos_square"; legacyId := some s!"{Helpers.sine}:40"; shape := .antiderivRec
  x := "x"; body := Toolkit.Statements.Helpers.integrationRec_mul (.pow Toolkit.Statements.Helpers.integrationRec_x (Toolkit.Statements.Helpers.integrationRec_v "m")) (Toolkit.Statements.Helpers.integrationRec_sq (Toolkit.Statements.Helpers.cos Helpers.halfArg))
  result := Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_mul Helpers.half (Toolkit.Statements.Helpers.integrationRec_v "I1")) (Toolkit.Statements.Helpers.integrationRec_mul Helpers.half (Toolkit.Statements.Helpers.integrationRec_v "I2"))
  integrals := [("I1", .pow Toolkit.Statements.Helpers.integrationRec_x (Toolkit.Statements.Helpers.integrationRec_v "m")), ("I2", Helpers.doubleArg)]
  independent := ["a", "b", "m", "n"]; priority := 190
  description := "x^m cos(θ)^2 = x^m/2 + x^m cos(2θ)/2 under the integral"
  provenance := Toolkit.Statements.Helpers.integrationRec_migrated s!"{Helpers.sine}:40" s!"{Helpers.sineM}#40"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.12 #51 -/
def rule55 : CRule where
  id := "integration.rubi_4_1_12_r51"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:51"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 2)) (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.int (-2)),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 10601
  description := "RUBI 4.1.12 #51"
  provenance := Toolkit.Statements.Helpers.integrationRec130_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:51" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#51"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule45 : CRule where
  id := "integration.rubi_4_1_12_r43"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "n") (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.var "n"))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.var "p") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.var "p") (.int 1),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 3910
  description := "RUBI 4.1.12 #43"
  provenance := Toolkit.Statements.Helpers.integrationRec14_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:43" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#43"

def rule46 : CRule where
  id := "integration.rubi_4_1_12_r44"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "n") (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.var "p") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.var "p") (.int 1),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 3920
  description := "RUBI 4.1.12 #44"
  provenance := Toolkit.Statements.Helpers.integrationRec14_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:44" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#44"

def rule56 : CRule where
  id := "integration.rubi_4_1_12_r52"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:52"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.var "n"))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 2)) (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.int (-2)),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 3940
  description := "RUBI 4.1.12 #52"
  provenance := Toolkit.Statements.Helpers.integrationRec14_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:52" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#52"

def rule93 : CRule where
  id := "integration.rubi_4_1_12_r81"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:81"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "p") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 3950
  description := "RUBI 4.1.12 #81"
  provenance := Toolkit.Statements.Helpers.integrationRec14_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:81" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#81"

def rule94 : CRule where
  id := "integration.rubi_4_1_12_r82"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:82"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "p") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 3960
  description := "RUBI 4.1.12 #82"
  provenance := Toolkit.Statements.Helpers.integrationRec14_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:82" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#82"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.12 #41 -/
def rule43 : CRule where
  id := "integration.rubi_4_1_12_r41"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .ne (.var "n") (.int 1),
    .int (.var "n")]
  priority := 11894
  description := "RUBI 4.1.12 #41"
  provenance := Toolkit.Statements.Helpers.integrationRec161_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:41" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#41"

/-- RUBI 4.1.12 #42 -/
def rule44 : CRule where
  id := "integration.rubi_4_1_12_r42"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .ne (.var "n") (.int 1),
    .int (.var "n")]
  priority := 11895
  description := "RUBI 4.1.12 #42"
  provenance := Toolkit.Statements.Helpers.integrationRec161_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:42" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#42"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.12 #11 -/
def rule11_x : CRule where
  id := "integration.rubi_4_1_12_r11_x"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:11"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "n") (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19039
  description := "RUBI 4.1.12 #11"
  provenance := Toolkit.Statements.Helpers.integrationRec194_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:11" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#11"

/-- RUBI 4.1.12 #10 -/
def rule10 : CRule where
  id := "integration.rubi_4_1_12_r10"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))))) (.var "p")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .eq (.var "n") (.int (-2)),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 19103
  description := "RUBI 4.1.12 #10"
  provenance := Toolkit.Statements.Helpers.integrationRec194_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:10" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#10"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.12 #9 -/
def rule9 : CRule where
  id := "integration.rubi_4_1_12_r9"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:9"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))))) (.var "p")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .eq (.var "n") (.int (-2)),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 19357
  description := "RUBI 4.1.12 #9"
  provenance := Toolkit.Statements.Helpers.integrationRec195_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:9" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#9"

/-- RUBI 4.1.12 #32 -/
def rule34 : CRule where
  id := "integration.rubi_4_1_12_r32"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))]
  independent := ["a", "b", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19358
  description := "RUBI 4.1.12 #32"
  provenance := Toolkit.Statements.Helpers.integrationRec195_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:32" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#32"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.12 #31 -/
def rule33_b : CRule where
  id := "integration.rubi_4_1_12_r31_b"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:31"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))]
  independent := ["a", "b", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19614
  description := "RUBI 4.1.12 #31"
  provenance := Toolkit.Statements.Helpers.integrationRec196_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:31" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#31"

/-- RUBI 4.1.12 #76 -/
def rule88 : CRule where
  id := "integration.rubi_4_1_12_r76"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:76"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "h") (.var "x")) (.pow (.var "f") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19615
  description := "RUBI 4.1.12 #76"
  provenance := Toolkit.Statements.Helpers.integrationRec196_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:76" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#76"

/-- RUBI 4.1.12 #12 -/
def rule12 : CRule where
  id := "integration.rubi_4_1_12_r12"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:12"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "n") (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19679
  description := "RUBI 4.1.12 #12"
  provenance := Toolkit.Statements.Helpers.integrationRec196_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:12" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#12"

/-- RUBI 4.1.12 #75 -/
def rule87 : CRule where
  id := "integration.rubi_4_1_12_r75"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:75"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "h") (.var "x")) (.pow (.var "f") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19680
  description := "RUBI 4.1.12 #75"
  provenance := Toolkit.Statements.Helpers.integrationRec196_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:75" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#75"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.12 #33 -/
def rule35 : CRule where
  id := "integration.rubi_4_1_12_r33"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "n")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))))]
  independent := ["c", "d", "e", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.app2 .add (.var "m") (.int 1)) (.var "n"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 1050
  description := "RUBI 4.1.12 #33"
  provenance := Toolkit.Statements.Helpers.integrationRec3_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:33" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#33"

/-- RUBI 4.1.12 #34 -/
def rule36_listRule34 : CRule where
  id := "integration.rubi_4_1_12_r34"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.var "n"))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))))]
  independent := ["c", "d", "e", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.app2 .add (.var "m") (.int 1)) (.var "n"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 1060
  description := "RUBI 4.1.12 #34"
  provenance := Toolkit.Statements.Helpers.integrationRec3_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:34" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#34"

/-- RUBI 4.1.12 #45 -/
def rule47_listRule45 : CRule where
  id := "integration.rubi_4_1_12_r45"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.var "p") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 1360
  description := "RUBI 4.1.12 #45"
  provenance := Toolkit.Statements.Helpers.integrationRec3_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:45" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#45"

/-- RUBI 4.1.12 #46 -/
def rule48_listRule46 : CRule where
  id := "integration.rubi_4_1_12_r46"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.var "p") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 1370
  description := "RUBI 4.1.12 #46"
  provenance := Toolkit.Statements.Helpers.integrationRec3_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:46" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#46"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- (e x)^m sin(c + d x^n) by parts for m < -1 -/
def rule37 : CRule where
  id := "integration.power_sin_power_by_parts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "n")) (.pow (.app2 .mul (.pow (.var "e") (.var "n")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))))]
  independent := ["c", "d", "e", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "m")]
  priority := 2420
  description := "(e x)^m sin(c + d x^n) by parts for m < -1"
  provenance := Toolkit.Statements.Helpers.integrationRec7_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:35" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#35"

/-- (e x)^m cos(c + d x^n) by parts for m < -1 -/
def rule38 : CRule where
  id := "integration.power_cos_power_by_parts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.pow (.app2 .mul (.pow (.var "e") (.var "n")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))))]
  independent := ["c", "d", "e", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "m")]
  priority := 2430
  description := "(e x)^m cos(c + d x^n) by parts for m < -1"
  provenance := Toolkit.Statements.Helpers.integrationRec7_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:36" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#36"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec8_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Statements.Helpers.integrationRec8_repo, locator := legacy, revision := some Toolkit.Statements.Helpers.integrationRec8_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- x^m sin(a + b x^n)^p reduced by parts twice, for m < -2n + 1 -/
def rule49 : CRule where
  id := "integration.power_sin_power_reduction"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n")))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n")))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "m"),
    .gt (.app2 .add (.app2 .mul (.int (-2)) (.var "n")) (.int 1)) (.var "m"),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)]
  priority := 2700
  description := "x^m sin(a + b x^n)^p reduced by parts twice, for m < -2n + 1"
  provenance := Helpers.integrationRec8_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:47" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#47"

/-- x^m cos(a + b x^n)^p reduced by parts twice, for m < -2n + 1 -/
def rule50 : CRule where
  id := "integration.power_cos_power_reduction"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n")))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n")))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "m"),
    .gt (.app2 .add (.app2 .mul (.int (-2)) (.var "n")) (.int 1)) (.var "m"),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)]
  priority := 2710
  description := "x^m cos(a + b x^n)^p reduced by parts twice, for m < -2n + 1"
  provenance := Helpers.integrationRec8_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:48" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#48"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec9_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Statements.Helpers.integrationRec9_repo, locator := legacy, revision := some Toolkit.Statements.Helpers.integrationRec9_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- RUBI 4.1.12 #53 -/
def rule57 : CRule where
  id := "integration.rubi_4_1_12_r53"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 2)) (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.int (-2)),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 2720
  description := "RUBI 4.1.12 #53"
  provenance := Helpers.integrationRec9_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:53" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#53"

/-- RUBI 4.1.12 #54 -/
def rule58 : CRule where
  id := "integration.rubi_4_1_12_r54"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 2)) (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.int (-2)),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 2730
  description := "RUBI 4.1.12 #54"
  provenance := Helpers.integrationRec9_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:54" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#54"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.12 #17 -/
def rule19 : CRule where
  id := "integration.rubi_4_1_12_r17"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  priority := 204577
  description := "RUBI 4.1.12 #17"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:17" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#17"

/-- RUBI 4.1.12 #18 -/
def rule20 : CRule where
  id := "integration.rubi_4_1_12_r18"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:18"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  priority := 204578
  description := "RUBI 4.1.12 #18"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:18" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#18"

/-- RUBI 4.1.12 #27 -/
def rule29 : CRule where
  id := "integration.rubi_4_1_12_r27"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:27"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .or (.or (.eq (.var "p") (.int 1)) (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int (.var "p")),
    .or (.or (.eq (.var "p") (.int 1)) (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0)),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204587
  description := "RUBI 4.1.12 #27"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:27" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#27"

/-- RUBI 4.1.12 #28 -/
def rule30 : CRule where
  id := "integration.rubi_4_1_12_r28"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:28"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .or (.or (.eq (.var "p") (.int 1)) (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int (.var "p")),
    .or (.or (.eq (.var "p") (.int 1)) (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0)),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204588
  description := "RUBI 4.1.12 #28"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:28" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#28"

/-- RUBI 4.1.12 #61 -/
def rule69 : CRule where
  id := "integration.rubi_4_1_12_r61"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:61"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))))))))) (.var "p")))]
  substs := [("I1", (.pow (.var "x") (.app2 .add (.var "m") (.int 1))))]
  independent := ["m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .ne (.var "m") (.int (-1)),
    .int (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))),
    .gt (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.int 0),
    .nint (.var "n"),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204627
  description := "RUBI 4.1.12 #61"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:61" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#61"

/-- RUBI 4.1.12 #62 -/
def rule70 : CRule where
  id := "integration.rubi_4_1_12_r62"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:62"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))))))))) (.var "p")))]
  substs := [("I1", (.pow (.var "x") (.app2 .add (.var "m") (.int 1))))]
  independent := ["m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .ne (.var "m") (.int (-1)),
    .int (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))),
    .gt (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.int 0),
    .nint (.var "n"),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204628
  description := "RUBI 4.1.12 #62"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:62" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#62"

/-- RUBI 4.1.12 #69 -/
def rule77 : CRule where
  id := "integration.rubi_4_1_12_r69"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:69"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  priority := 204635
  description := "RUBI 4.1.12 #69"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:69" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#69"

/-- RUBI 4.1.12 #70 -/
def rule78 : CRule where
  id := "integration.rubi_4_1_12_r70"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:70"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  priority := 204636
  description := "RUBI 4.1.12 #70"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:70" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#70"

/-- RUBI 4.1.12 #73 -/
def rule81 : CRule where
  id := "integration.rubi_4_1_12_r73"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:73"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "n") (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")) (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "g") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h")) (.pow (.var "f") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "h") (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.pow (.var "f") (.int (-1))))) (.var "m")))))]
  substs := [("I1", (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))]
  independent := ["g", "h", "m", "a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 204639
  description := "RUBI 4.1.12 #73"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:73" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#73"

/-- RUBI 4.1.12 #74 -/
def rule82 : CRule where
  id := "integration.rubi_4_1_12_r74"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:74"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "n") (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")) (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "g") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h")) (.pow (.var "f") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "h") (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.pow (.var "f") (.int (-1))))) (.var "m")))))]
  substs := [("I1", (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))]
  independent := ["g", "h", "m", "a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 204640
  description := "RUBI 4.1.12 #74"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:74" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#74"

/-- RUBI 4.1.12 #77 -/
def rule89 : CRule where
  id := "integration.rubi_4_1_12_r77"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:77"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))))]
  independent := ["g", "h", "m", "a", "b", "c", "d", "e", "f", "n", "p"]
  priority := 204645
  description := "RUBI 4.1.12 #77"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:77" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#77"

/-- RUBI 4.1.12 #78 -/
def rule90 : CRule where
  id := "integration.rubi_4_1_12_r78"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:78"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))))]
  independent := ["g", "h", "m", "a", "b", "c", "d", "e", "f", "n", "p"]
  priority := 204646
  description := "RUBI 4.1.12 #78"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:78" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#78"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.12 #19 -/
def rule21 : CRule where
  id := "integration.rubi_4_1_12_r19"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:19"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "u0", "u1", "n", "p"]
  conditions := [.ne (.var "u1") (.int 0)]
  priority := 204579
  description := "RUBI 4.1.12 #19"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:19" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#19"

/-- RUBI 4.1.12 #20 -/
def rule22 : CRule where
  id := "integration.rubi_4_1_12_r20"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:20"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "u0", "u1", "n", "p"]
  conditions := [.ne (.var "u1") (.int 0)]
  priority := 204580
  description := "RUBI 4.1.12 #20"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:20" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#20"

/-- RUBI 4.1.12 #79 -/
def rule91 : CRule where
  id := "integration.rubi_4_1_12_r79"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:79"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))))))) (.var "p"))))]
  independent := ["v0", "v1", "m", "a", "b", "c", "d", "u0", "u1", "n", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0)]
  priority := 204647
  description := "RUBI 4.1.12 #79"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:79" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#79"

/-- RUBI 4.1.12 #80 -/
def rule92 : CRule where
  id := "integration.rubi_4_1_12_r80"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:80"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))))))) (.var "p"))))]
  independent := ["v0", "v1", "m", "a", "b", "c", "d", "u0", "u1", "n", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0)]
  priority := 204648
  description := "RUBI 4.1.12 #80"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:80" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#80"

end

end OSR.Rubi.S4_1_12
