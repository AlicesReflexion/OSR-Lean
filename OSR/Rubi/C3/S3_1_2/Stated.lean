module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.Toolkit
public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.IntegrationRec172
public import OSR.RecLin
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.TrinomialPrimitive
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.2: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_1_2

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def rule10_raise : CRule where
  id := "integration.rubi_3_1_2_r10_raise"
  legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:10"
  shape := .antiderivRec
  x := "x"
  body := Toolkit.Statements.term (.var "p")
  result := .app2 .add Toolkit.Statements.first (.app2 .mul Toolkit.Statements.logRaise_coeff (.var "I1"))
  integrals := [("I1", Toolkit.Statements.lifted)]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  conditions := [.ne Toolkit.Statements.denom (.int 0)]
  priority := 19068
  description := "RUBI 3.1.2 #10: raise the logarithm power by parts"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:10"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#10"}]}

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

def rule11_weight : CRule where
  id := "integration.rubi_3_1_2_r11_weight"
  legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:11"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "q"))) (.var "m"))
    (Toolkit.Statements.logPower (.var "x"))
  result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.app2 .mul (.var "m") (.var "q"))) (Toolkit.Statements.logPower (.var "x")))]
  independent := ["a", "b", "c", "d", "m", "n", "p", "q"]
  conditions := []
  priority := 5520
  description := "RUBI 3.1.2 #11: extract d^m without dividing by a power of x"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:11"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#11"}]}

end

section
open OSR OSR.Calculus

def rule9 : CRule where
  id := "integration.release4173_3_1_2_r9"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m:9"
  x := "x"
  shape := .antiderivSubst
  body := Toolkit.Statements.lp46LogSubstitution_mul (Toolkit.Statements.lp46LogSubstitution_pow (Toolkit.Statements.lp46LogSubstitution_v "x") (Toolkit.Statements.lp46LogSubstitution_v "m")) (Toolkit.Statements.lp46LogSubstitution_pow (Toolkit.Statements.lp46LogSubstitution_affine Toolkit.Statements.coordinate) (Toolkit.Statements.lp46LogSubstitution_v "p"))
  result := Toolkit.Statements.lp46LogSubstitution_mul (Toolkit.Statements.lp46LogSubstitution_mul (.int 1) (Toolkit.Statements.lp46LogSubstitution_pow (Toolkit.Statements.lp46LogSubstitution_pow (Toolkit.Statements.lp46LogSubstitution_v "c") Toolkit.Statements.shift) (.int (-1)))) (Toolkit.Statements.lp46LogSubstitution_v "I1")
  integrals := [("I1",Toolkit.Statements.lp46LogSubstitution_mul (.app1 .exp (Toolkit.Statements.lp46LogSubstitution_mul Toolkit.Statements.shift (Toolkit.Statements.lp46LogSubstitution_v "x"))) (Toolkit.Statements.lp46LogSubstitution_pow (Toolkit.Statements.lp46LogSubstitution_affine (Toolkit.Statements.lp46LogSubstitution_v "x")) (Toolkit.Statements.lp46LogSubstitution_v "p")))]
  substs := [("I1",Toolkit.Statements.coordinate)]
  conditions := [.int (Toolkit.Statements.lp46LogSubstitution_v "m")]
  independent := ["a","b","c","m","p"]
  priority := 2806
  description := "Substitute the logarithm of c*x in an integer-weighted logarithmic integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#9", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule5 : CRule where
  id := "integration.release4173_3_1_2_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m:5"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.pow (.app2 .add (.var "m") (.int (1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))))]
  conditions := [.ne (.var "m") (.int (-1)), .gt (.var "p") (.int (0)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  priority := 2802
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule6 : CRule where
  id := "integration.release4173_3_1_2_r6"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m:6"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int (1))))))]
  conditions := [.ne (.var "m") (.int (-1)), .gt (.int (-1)) (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  priority := 2803
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#6", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationRec172 OSR.IntegrationFindings Filter Topology

def Helpers.logMono : String := "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p"

/-- `Int[(a + b Log[c x^n])/x, x] := (a + b Log[c x^n])^2/(2 b n)`. -/
def rule1_logLinearOverX : CRule where
  id := "integration.log_linear_over_x"; legacyId := some s!"{Helpers.logMono}:1"; shape := .antideriv
  x := "x"; body := Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_add (Toolkit.Statements.Helpers.integration_v "a") (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_v "b") (Toolkit.Statements.Helpers.logCxn "c" "n"))) (Toolkit.Statements.Helpers.integration_inv Toolkit.Statements.Helpers.integration_x)
  result := Toolkit.Statements.Helpers.integration_mul (.pow (Toolkit.Statements.Helpers.integration_add (Toolkit.Statements.Helpers.integration_v "a") (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_v "b") (Toolkit.Statements.Helpers.logCxn "c" "n"))) (.int 2))
    (Toolkit.Statements.Helpers.integration_inv (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_mul (.int 2) (Toolkit.Statements.Helpers.integration_v "b")) (Toolkit.Statements.Helpers.integration_v "n")))
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "n"]; priority := 30
  description := "Antiderivative of (a + b log(c x^n))/x"
  provenance := Toolkit.Statements.Helpers.integration_migrated s!"{Helpers.logMono}:1" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#1"

/-- `Int[(d x)^m (a + b Log[c x^n]), x] := (d x)^(m+1) (a + b Log[c x^n])/(d (m+1))
- b n (d x)^(m+1)/(d (m+1)^2)` for `m ≠ -1`. -/
def rule4_powerLogLinear : CRule where
  id := "integration.power_log_linear"; legacyId := some s!"{Helpers.logMono}:4"; shape := .antideriv
  x := "x"; body := Toolkit.Statements.Helpers.integration_mul (.pow (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_v "d") Toolkit.Statements.Helpers.integration_x) (Toolkit.Statements.Helpers.integration_v "m")) Toolkit.Statements.Helpers.logLinear
  result := Toolkit.Statements.Helpers.integration_add (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_mul (.pow (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_v "d") Toolkit.Statements.Helpers.integration_x) (Toolkit.Statements.Helpers.succ "m")) Toolkit.Statements.Helpers.logLinear) (Toolkit.Statements.Helpers.integration_inv (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_v "d") (Toolkit.Statements.Helpers.succ "m"))))
    (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_mul (.int (-1)) (Toolkit.Statements.Helpers.integration_v "b")) (Toolkit.Statements.Helpers.integration_v "n")) (.pow (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_v "d") Toolkit.Statements.Helpers.integration_x) (Toolkit.Statements.Helpers.succ "m")))
      (Toolkit.Statements.Helpers.integration_inv (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_v "d") (Toolkit.Statements.Helpers.integration_sq (Toolkit.Statements.Helpers.succ "m")))))
  independent := ["a", "b", "c", "d", "m", "n"]; conditions := [Toolkit.Statements.Helpers.neMinusOne "m",
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]; priority := 90
  description := "Antiderivative of (d x)^m (a + b log(c x^n))"
  provenance := Toolkit.Statements.Helpers.integration_migrated s!"{Helpers.logMono}:4" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#4"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule3 : CRule where
  id := "integration.rubi_3_1_2_r3"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .eq (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 3700
  description := "RUBI 3.1.2 #3"
  provenance := Toolkit.Statements.Helpers.integrationRec14_migrated "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:3" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#3"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.1.2 #12 -/
def rule12 : CRule where
  id := "integration.rubi_3_1_2_r12"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d1") (.pow (.var "x") (.var "q1"))) (.var "m1")) (.pow (.app2 .mul (.var "d2") (.pow (.var "x") (.var "q2"))) (.var "m2"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d1") (.pow (.var "x") (.var "q1"))) (.var "m1")) (.pow (.app2 .mul (.var "d2") (.pow (.var "x") (.var "q2"))) (.var "m2"))) (.pow (.pow (.var "x") (.app2 .add (.app2 .mul (.var "m1") (.var "q1")) (.app2 .mul (.var "m2") (.var "q2")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.var "m1") (.var "q1")) (.app2 .mul (.var "m2") (.var "q2")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d1", "d2", "m1", "m2", "n", "p", "q1", "q2"]
  conditions := [.ne (.var "d1") (.int 0),
    .ne (.var "q1") (.int 0),
    .ne (.var "m1") (.int 0),
    .ne (.var "d2") (.int 0),
    .ne (.var "q2") (.int 0),
    .ne (.var "m2") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 11906
  description := "RUBI 3.1.2 #12"
  provenance := Toolkit.Statements.Helpers.integrationRec162_migrated "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:12" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#12"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.1.2 #10 -/
def rule10 : CRule where
  id := "integration.rubi_3_1_2_r10"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))))]
  substs := [("I1", (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19068
  description := "RUBI 3.1.2 #10"
  provenance := Toolkit.Statements.Helpers.integrationRec194_migrated "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:10" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#10"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.1.2 #7 -/
def rule7 : CRule where
  id := "integration.rubi_3_1_2_r7"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:7"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app1 .ln (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["c", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19390
  description := "RUBI 3.1.2 #7"
  provenance := Toolkit.Statements.Helpers.integrationRec195_migrated "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:7" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#7"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.1.2 #2 -/
def rule2 : CRule where
  id := "integration.rubi_3_1_2_r2"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.var "p")))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19644
  description := "RUBI 3.1.2 #2"
  provenance := Toolkit.Statements.Helpers.integrationRec196_migrated "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:2" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#2"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- (d x)^m = d^m x^m under the integral of (d x)^m/log(c x^n) -/
def rule8 : CRule where
  id := "integration.monomial_over_log_scale"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["c", "d", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))]
  priority := 4200
  description := "(d x)^m = d^m x^m under the integral of (d x)^m/log(c x^n)"
  provenance := Toolkit.Statements.Helpers.integrationRec22_migrated "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:8" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#8"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.1.2 #11 -/
def rule11 : CRule where
  id := "integration.rubi_3_1_2_r11"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "q"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "q"))) (.var "m")) (.pow (.pow (.var "x") (.app2 .mul (.var "m") (.var "q"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "m") (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "m", "n", "p", "q"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 5520
  description := "RUBI 3.1.2 #11"
  provenance := Toolkit.Statements.Helpers.integrationRec29_migrated "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:11" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#11"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.1.2 #5 -/
def rule5_listRule5 : CRule where
  id := "integration.rubi_3_1_2_r5"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  conditions := [.ne (.var "m") (.int (-1)),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 920
  description := "RUBI 3.1.2 #5"
  provenance := Toolkit.Statements.Helpers.integrationRec3_migrated "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:5" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#5"

/-- The heads `rule5_listRule5` uses, with their registered meanings. -/
noncomputable def rule5_listRule5.heads : List OSR.HeadSem := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.1.2 #6 -/
def rule6_listRule6 : CRule where
  id := "integration.rubi_3_1_2_r6"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  conditions := [.ne (.var "m") (.int (-1)),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 1720
  description := "RUBI 3.1.2 #6"
  provenance := Toolkit.Statements.Helpers.integrationRec5_migrated "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:6" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#6"

/-- The heads `rule6_listRule6` uses, with their registered meanings. -/
noncomputable def rule6_listRule6.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S3_1_2
