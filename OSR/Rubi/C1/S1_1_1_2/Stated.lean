module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.2: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_2

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def rule15_logs : CRule where
  id := "integration.release4173_1_1_1_2_r15_logs"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:15"
  shape := .antideriv
  x := "x"
  body := Toolkit.Statements.productInv
  result := .app2 .mul (.app2 .sub (Toolkit.Statements.halfLog (Toolkit.Statements.linearParts_affine "a" "b")) (Toolkit.Statements.halfLog (Toolkit.Statements.linearParts_affine "c" "d")))
    (.pow Toolkit.Statements.det (.int (-1)))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne Toolkit.Statements.det (.int 0)]
  priority := 47
  description := "RUBI 1.1.1.2 #15: close distinct simple poles with real logarithms"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#15"}]}

def rule15_coincident : CRule where
  id := "integration.release4173_1_1_1_2_r15_coincident"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:15"
  shape := .antideriv
  x := "x"
  body := Toolkit.Statements.productInv
  result := .app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (Toolkit.Statements.linearParts_affine "c" "d")) (.int (-1)))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq Toolkit.Statements.det (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 47
  description := "RUBI 1.1.1.2 #15: coincident poles with nonzero first slope"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#15"}]}

def rule15_constant : CRule where
  id := "integration.release4173_1_1_1_2_r15_constant"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:15"
  shape := .antideriv
  x := "x"
  body := Toolkit.Statements.productInv
  result := .app2 .mul (.var "x") Toolkit.Statements.productInv
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.var "b") (.int 0),
    .eq (.var "d") (.int 0)]
  priority := 47
  description := "RUBI 1.1.1.2 #15: two constant factors"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#15"}]}

end

section
open OSR OSR.Calculus Filter Topology

def rule5 : CRule where
  id := "integration.release4173_1_1_1_2_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:5"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))
  result := .var "I1"
  integrals := [("I1",.pow (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int (2))))) (.var "m"))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0)), .or (.int (.var "m")) (.gt (.var "a") (.int (0))), .or (.int (.var "m")) (.gt (.var "c") (.int (0)))]
  priority := 39
  description := "Combine same-power polynomial factors after cancellation of the interior coefficients."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rule31 : CRule where
  id := "integration.release4173_1_1_1_2_r31"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:31"
  x := "x"
  shape := .antiderivSubst
  body := .app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1)))
  result := .app2 .mul (.app2 .mul (.int (2)) (.pow (.var "b") (.int (-1)))) (.var "I1")
  integrals := [("I1",.app2 .mul (.int (1)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "x") (.int (2)))) (.pow (.var "b") (.int (-1))))) (.int 2)) (.int (-1))))]
  conditions := [.gt (.var "c") (.int (0))]
  independent := ["b", "c", "d"]
  priority := 63
  description := "Substitute a real square root in a rational or radical integrand."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#31", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}
  substs := [("I1",.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2))]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule15 : CRule where
  id := "integration.release4173_1_1_1_2_r15"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:15"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int (1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))), ("I2", (.app2 .mul (.int (1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  independent := ["a", "b", "c", "d"]
  priority := 47
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#15", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule16 : CRule where
  id := "integration.release4173_1_1_1_2_r16"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:16"
  x := "x"
  shape := .antideriv
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.int (1)))) (.int (-1))))
  integrals := []
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (2))) (.int (0)), .ne (.var "m") (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "m", "n"]
  priority := 48
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#16", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule18 : CRule where
  id := "integration.release4173_1_1_1_2_r18"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:18"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int (2))))) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.var "m")) (.int (-1)))) (.app2 .mul (.var "a") (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int (2))))) (.var "n")))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0)), .eq (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1)), .gt (.var "m") (.int (0)), .or (.int (.var "m")) (.gt (.var "a") (.int (0))), .or (.int (.var "m")) (.gt (.var "c") (.int (0))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "m", "n"]
  priority := 50
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#18", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open Filter Topology
open OSR OSR.Calculus

def listRule21 : CRule where
  id := "integration.rubi_1_1_1_2_r21"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:21"
  shape := .antideriv; x := "x"
  body := Toolkit.Statements.Helpers.integrationAcosh_mul (.int 1) (Toolkit.Statements.Helpers.integrationAcosh_inv (Toolkit.Statements.Helpers.integrationAcosh_mul (Toolkit.Statements.Helpers.integrationAcosh_sqrt (Toolkit.Statements.Helpers.integrationAcosh_add (Toolkit.Statements.Helpers.integrationAcosh_v "a") (Toolkit.Statements.Helpers.integrationAcosh_mul (Toolkit.Statements.Helpers.integrationAcosh_v "b") Toolkit.Statements.Helpers.integrationAcosh_x))) (Toolkit.Statements.Helpers.integrationAcosh_sqrt (Toolkit.Statements.Helpers.integrationAcosh_add (Toolkit.Statements.Helpers.integrationAcosh_v "c") (Toolkit.Statements.Helpers.integrationAcosh_mul (Toolkit.Statements.Helpers.integrationAcosh_v "d") Toolkit.Statements.Helpers.integrationAcosh_x)))))
  result := Toolkit.Statements.Helpers.integrationAcosh_mul (.app1 .arccosh (Toolkit.Statements.Helpers.integrationAcosh_mul (Toolkit.Statements.Helpers.integrationAcosh_mul (Toolkit.Statements.Helpers.integrationAcosh_v "b") Toolkit.Statements.Helpers.integrationAcosh_x) (Toolkit.Statements.Helpers.integrationAcosh_inv (Toolkit.Statements.Helpers.integrationAcosh_v "a")))) (Toolkit.Statements.Helpers.integrationAcosh_inv (Toolkit.Statements.Helpers.integrationAcosh_v "b"))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (Toolkit.Statements.Helpers.integrationAcosh_add (Toolkit.Statements.Helpers.integrationAcosh_v "a") (Toolkit.Statements.Helpers.integrationAcosh_v "c")) (.int 0), .eq (Toolkit.Statements.Helpers.integrationAcosh_add (Toolkit.Statements.Helpers.integrationAcosh_v "b") (Toolkit.Statements.Helpers.integrationAcosh_mul (.int (-1)) (Toolkit.Statements.Helpers.integrationAcosh_v "d"))) (.int 0), .gt (Toolkit.Statements.Helpers.integrationAcosh_v "a") (.int 0)]
  priority := 73120
  description := "RUBI 1.1.1.2 #21: product of square roots"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:21", revision := some "be375cfd62c2ef990b0207f863123d1f83e8e929", license := some "MIT" },
    { name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#21", revision := some "61e9c18ea248061cd83c67882f7c91a73cef912d", license := some "MIT" }] }

end

section
open OSR OSR.Calculus Filter Topology

def Helpers.linPair : String := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n"

/-- `Int[1/((a + b x) (c + d x)), x] := b/(b c - a d) Int[1/(a + b x), x]
- d/(b c - a d) Int[1/(c + d x), x]` for `b c - a d ≠ 0`. -/
def listRule3 : CRule where
  id := "integration.partial_fractions_linear"; legacyId := some s!"{Helpers.linPair}:3"
  shape := .antiderivRec; x := "x"
  body := Toolkit.Statements.Helpers.integrationRec_mul (.int 1) (Toolkit.Statements.Helpers.integrationRec_inv (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "a") (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "b") Toolkit.Statements.Helpers.integrationRec_x)) (Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "c") (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "d") Toolkit.Statements.Helpers.integrationRec_x))))
  result := Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "b") (Toolkit.Statements.Helpers.integrationRec_inv Toolkit.Statements.Helpers.detBC)) (Toolkit.Statements.Helpers.integrationRec_v "I1"))
    (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_mul (.int (-1)) (Toolkit.Statements.Helpers.integrationRec_v "d")) (Toolkit.Statements.Helpers.integrationRec_inv Toolkit.Statements.Helpers.detBC)) (Toolkit.Statements.Helpers.integrationRec_v "I2"))
  integrals := [("I1", Toolkit.Statements.Helpers.integrationRec_mul (.int 1) (Toolkit.Statements.Helpers.integrationRec_inv (Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "a") (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "b") Toolkit.Statements.Helpers.integrationRec_x)))),
    ("I2", Toolkit.Statements.Helpers.integrationRec_mul (.int 1) (Toolkit.Statements.Helpers.integrationRec_inv (Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "c") (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "d") Toolkit.Statements.Helpers.integrationRec_x))))]
  independent := ["a", "b", "c", "d"]; conditions := [.ne Toolkit.Statements.Helpers.detBC (.int 0)]; priority := 250
  description := "Partial fractions of 1/((a + b x) (c + d x))"
  provenance := Toolkit.Statements.Helpers.integrationRec_migrated s!"{Helpers.linPair}:3" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#3"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule4 : CRule where
  id := "integration.rubi_1_1_1_2_r1"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:1"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 2))) (.int (-1))))
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.var "m") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 3000
  description := "RUBI 1.1.1.2 #1"
  provenance := Toolkit.Statements.Helpers.integrationRec13_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:1" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Statements.Helpers.integrationRec16_repo, locator := legacy, revision := some Toolkit.Statements.Helpers.integrationRec16_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- (a + b x)^m (c + d x)^n for m + n + 2 = 0 -/
def listRule4 : CRule where
  id := "integration.linear_linear_power"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0),
    .ne (.var "m") (.int (-1))]
  priority := 3600
  description := "(a + b x)^m (c + d x)^n for m + n + 2 = 0"
  provenance := Helpers.migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:4" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#4"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.1.2 #2 -/
def listRule2 : CRule where
  id := "integration.linear_linear_reciprocal"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)]
  priority := 3700
  description := "RUBI 1.1.1.2 #2"
  provenance := Toolkit.Statements.Helpers.integrationRec18_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:2" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#2"

end

section
open Calculus

/-- RUBI 1.1.1.2, Toolkit.Statements.Helpers.integrationRecovered_source rule 22 (OSR legacy ID). -/
def listRule22_source : CRule where
  id := "integration.source_1_1_1_2_r22"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:22"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 1) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_v "x"))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v
    "d") (Toolkit.Statements.Helpers.integrationRecovered_v "x"))) (Toolkit.Statements.Helpers.integrationRecovered_z 2))) (Toolkit.Statements.Helpers.integrationRecovered_z (-1))))
  result := (Toolkit.Statements.Helpers.integrationRecovered_v "osrIntegral1")
  integrals := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 1) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_v "c")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1))
    (Toolkit.Statements.Helpers.integrationRecovered_v "b")) (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "c")))) (Toolkit.Statements.Helpers.integrationRecovered_v "x"))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_z 2))) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_v
    "x") (Toolkit.Statements.Helpers.integrationRecovered_z 2)))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [(.eq (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_v "d")) (Toolkit.Statements.Helpers.integrationRecovered_z 0)), (.gt (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_v "c")) (Toolkit.Statements.Helpers.integrationRecovered_z 0))]
  priority := 100027
  description := "RUBI 1.1.1.2, source rule 22 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:22"
    "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#22" "4.16.1"

/-- RUBI 1.1.1.2, Toolkit.Statements.Helpers.integrationRecovered_source rule 23 (OSR legacy ID). -/
def listRule23_source : CRule where
  id := "integration.source_1_1_1_2_r23"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:23"
  x := "x"
  shape := .antiderivSubst
  body := (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 1) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_v "x"))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "c") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v
    "d") (Toolkit.Statements.Helpers.integrationRecovered_v "x"))) (Toolkit.Statements.Helpers.integrationRecovered_z 2))) (Toolkit.Statements.Helpers.integrationRecovered_z (-1))))
  result := (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))) (Toolkit.Statements.Helpers.integrationRecovered_v "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 1) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_v "c")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v
    "a")) (Toolkit.Statements.Helpers.integrationRecovered_v "d"))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "d") (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_v "x") (Toolkit.Statements.Helpers.integrationRecovered_z 2)))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))))]
  substs := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_v "x"))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)))]
  independent := ["a", "b", "c", "d"]
  conditions := [(.gt (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_v "c")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "a")) (Toolkit.Statements.Helpers.integrationRecovered_v "d"))) (Toolkit.Statements.Helpers.integrationRecovered_z 0)), (.gt (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_z
    0))]
  priority := 100028
  description := "RUBI 1.1.1.2, source rule 23 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:23"
    "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#23" "4.16.1"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.1.2 #1 -/
def rule1 : CRule where
  id := "integration.release4173_1_1_1_2_r1"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "m")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.var "n")))))]
  independent := ["u", "a", "b", "m", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 200039
  description := "Rubi 4.17.3.0 1.1.1.2 #1"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#1"

/-- Rubi 4.17.3.0 1.1.1.2 #2 -/
def rule2 : CRule where
  id := "integration.release4173_1_1_1_2_r2"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "m")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.var "n")))))]
  independent := ["u", "a", "b", "m", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 200040
  description := "Rubi 4.17.3.0 1.1.1.2 #2"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#2"

/-- Rubi 4.17.3.0 1.1.1.2 #3 -/
def rule3 : CRule where
  id := "integration.release4173_1_1_1_2_r3"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.var "n")))))]
  independent := ["u", "a", "b", "m", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 200041
  description := "Rubi 4.17.3.0 1.1.1.2 #3"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#3"

/-- RUBI 1.1.1.2 #5 -/
def rule6 : CRule where
  id := "integration.rubi_1_1_1_2_r5"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "m", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0)]
  priority := 200044
  description := "RUBI 1.1.1.2 #5"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:5" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#5"

/-- RUBI 1.1.1.2 #6 -/
def rule7 : CRule where
  id := "integration.rubi_1_1_1_2_r6"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.int (-1))))
  result := (.app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200045
  description := "RUBI 1.1.1.2 #6"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:6" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#6"

/-- RUBI 1.1.1.2 #7 -/
def rule8 : CRule where
  id := "integration.rubi_1_1_1_2_r7"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1)))))]
  independent := ["a", "b", "m", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .int (.app2 .add (.var "m") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))),
    .gt (.int 0) (.app2 .add (.var "m") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200046
  description := "RUBI 1.1.1.2 #7"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:7" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#7"

/-- Rubi 4.17.3.0 1.1.1.2 #9 -/
def rule9 : CRule where
  id := "integration.release4173_1_1_1_2_r9"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app1 .arccosh (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "a") (.int (-1))))) (.pow (.app2 .mul (.var "b") (.app2 .root (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2))) (.int (-1))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .gt (.var "a") (.int 0),
    .gt (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200047
  description := "Rubi 4.17.3.0 1.1.1.2 #9"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#9"

/-- Rubi 4.17.3.0 1.1.1.2 #10 -/
def rule10 : CRule where
  id := "integration.release4173_1_1_1_2_r10"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.app2 .root (.var "c") (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .gt (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200048
  description := "Rubi 4.17.3.0 1.1.1.2 #10"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#10"

/-- Rubi 4.17.3.0 1.1.1.2 #11 -/
def rule11 : CRule where
  id := "integration.release4173_1_1_1_2_r11"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:11"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ge (.int 0) (.var "c"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200049
  description := "Rubi 4.17.3.0 1.1.1.2 #11"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#11"

/-- Rubi 4.17.3.0 1.1.1.2 #17 -/
def rule17 : CRule where
  id := "integration.release4173_1_1_1_2_r17"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))]
  independent := ["a", "b", "m", "c", "d", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)),
    .gt (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)]
  priority := 200053
  description := "Rubi 4.17.3.0 1.1.1.2 #17"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#17"

/-- Rubi 4.17.3.0 1.1.1.2 #19 -/
def rule19 : CRule where
  id := "integration.release4173_1_1_1_2_r19"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "m", "c", "d", "n"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .rat (.var "n"),
    .nint (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200055
  description := "Rubi 4.17.3.0 1.1.1.2 #19"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#19"

/-- Rubi 4.17.3.0 1.1.1.2 #20 -/
def rule20 : CRule where
  id := "integration.release4173_1_1_1_2_r20"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))]
  independent := ["a", "b", "m", "c", "d", "n"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .rat (.var "n"),
    .nint (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200056
  description := "Rubi 4.17.3.0 1.1.1.2 #20"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#20"

/-- Rubi 4.17.3.0 1.1.1.2 #21 -/
def rule21 : CRule where
  id := "integration.release4173_1_1_1_2_r21"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))]
  independent := ["a", "b", "m", "c", "d", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .or (.or (.or (.nint (.var "n")) (.eq (.var "c") (.int 0))) (.gt (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "m")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 1)))))) (.gt (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)),
    .or (.or (.or (.nint (.var "n")) (.ge (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.int 7) (.var "m")) (.app2 .mul (.int 4) (.var "n"))) (.int 4)))) (.gt (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "m")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 1)))))) (.gt (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0))]
  priority := 200057
  description := "Rubi 4.17.3.0 1.1.1.2 #21"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#21"

/-- Rubi 4.17.3.0 1.1.1.2 #22 -/
def rule22 : CRule where
  id := "integration.release4173_1_1_1_2_r22"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))]
  independent := ["a", "b", "m", "c", "d", "n"]
  conditions := [.int (.var "m"),
    .gt (.int 0) (.var "m"),
    .int (.var "n"),
    .or (.or (.nint (.var "n")) (.ge (.int 0) (.var "n"))) (.ge (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0))]
  priority := 200058
  description := "Rubi 4.17.3.0 1.1.1.2 #22"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#22"

/-- Rubi 4.17.3.0 1.1.1.2 #23 -/
def rule23 : CRule where
  id := "integration.release4173_1_1_1_2_r23"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))]
  independent := ["a", "b", "m", "c", "d", "n"]
  conditions := [.int (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)),
    .ne (.var "m") (.int (-1)),
    .or (.or (.ge (.var "m") (.int (-1))) (.ge (.var "n") (.int (-1)))) (.ne (.var "a") (.int 0)),
    .or (.or (.or (.or (.ge (.var "m") (.int (-1))) (.ge (.var "n") (.int (-1)))) (.eq (.var "c") (.int 0))) (.ge (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0))) (.nint (.var "n")),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 200059
  description := "Rubi 4.17.3.0 1.1.1.2 #23"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#23"

/-- RUBI 1.1.1.2 #15 -/
def rule24 : CRule where
  id := "integration.rubi_1_1_1_2_r15"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 9) (.pow (.int 4) (.int (-1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.int (-4)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 5) (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 5) (.pow (.int 4) (.int (-1)))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.int 5) (.var "b")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 5) (.pow (.int 4) (.int (-1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 5) (.pow (.int 4) (.int (-1)))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .gt (.int 0) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200060
  description := "RUBI 1.1.1.2 #15"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:15" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#15"

/-- RUBI 1.1.1.2 #17 -/
def rule26 : CRule where
  id := "integration.rubi_1_1_1_2_r17"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 5) (.pow (.int 4) (.int (-1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.int (-2)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))) (.app2 .mul (.var "c") (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 5) (.pow (.int 4) (.int (-1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 5) (.pow (.int 4) (.int (-1)))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .gt (.int 0) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200062
  description := "RUBI 1.1.1.2 #17"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:17" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#17"

/-- RUBI 1.1.1.2 #18 -/
def rule27 : CRule where
  id := "integration.rubi_1_1_1_2_r18"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "m", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0),
    .int (.app2 .add (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0),
    .gt (.var "n") (.var "m"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 200063
  description := "RUBI 1.1.1.2 #18"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:18" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#18"

/-- Rubi 4.17.3.0 1.1.1.2 #30 -/
def rule30 : CRule where
  id := "integration.release4173_1_1_1_2_r30"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "c")))) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.var "b") (.var "d")) (.int 0),
    .gt (.app2 .add (.var "a") (.var "c")) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200066
  description := "Rubi 4.17.3.0 1.1.1.2 #30"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#30"

/-- Rubi 4.17.3.0 1.1.1.2 #32 -/
def rule32 : CRule where
  id := "integration.release4173_1_1_1_2_r32"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.pow (.var "b") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.pow (.var "b") (.int (-1))))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)))]
  independent := ["a", "b", "c", "d"]
  conditions := [.gt (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.pow (.var "b") (.int (-1))))) (.int 0),
    .or (.ge (.int 0) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "b")) (.pow (.var "d") (.int (-1)))))) (.gt (.var "b") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200068
  description := "Rubi 4.17.3.0 1.1.1.2 #32"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#32"

/-- Rubi 4.17.3.0 1.1.1.2 #33 -/
def rule33 : CRule where
  id := "integration.release4173_1_1_1_2_r33"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:33"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["b", "c", "d"]
  conditions := [.ge (.int 0) (.var "c"),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200069
  description := "Rubi 4.17.3.0 1.1.1.2 #33"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#33"

/-- Rubi 4.17.3.0 1.1.1.2 #34 -/
def rule34 : CRule where
  id := "integration.release4173_1_1_1_2_r34"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:34"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ge (.int 0) (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.pow (.var "b") (.int (-1))))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200070
  description := "Rubi 4.17.3.0 1.1.1.2 #34"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#34"

/-- Rubi 4.17.3.0 1.1.1.2 #39 -/
def rule39 : CRule where
  id := "integration.release4173_1_1_1_2_r39"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:39"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2))) (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.var "d") (.int (-1)))) (.app1 .arctan (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app1 .ln (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app1 .ln (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))))
  independent := ["a", "b", "c", "d"]
  conditions := [.gt (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200075
  description := "Rubi 4.17.3.0 1.1.1.2 #39"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#39"

/-- Rubi 4.17.3.0 1.1.1.2 #40 -/
def rule40 : CRule where
  id := "integration.release4173_1_1_1_2_r40"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:40"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.var "d") (.int (-1)))) (.app1 .arctan (.app2 .add (.app2 .mul (.int 1) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))))) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app1 .ln (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app1 .ln (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.int 1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.gt (.int 0) (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200076
  description := "Rubi 4.17.3.0 1.1.1.2 #40"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#40"

/-- RUBI 1.1.1.2 #10 -/
def listRule10 : CRule where
  id := "integration.rubi_1_1_1_2_r10"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "n")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "m", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .nint (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200089
  description := "RUBI 1.1.1.2 #10"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:10" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#10"

/-- RUBI 1.1.1.2 #11 -/
def listRule11 : CRule where
  id := "integration.rubi_1_1_1_2_r11"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))]
  independent := ["a", "b", "m", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .nint (.var "n"),
    .gt (.int 0) (.var "n")]
  priority := 200090
  description := "RUBI 1.1.1.2 #11"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:11" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#11"

/-- RUBI 1.1.1.2 #12 -/
def listRule12 : CRule where
  id := "integration.rubi_1_1_1_2_r12"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))]
  independent := ["a", "b", "m", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .or (.or (.or (.nint (.var "n")) (.eq (.var "c") (.int 0))) (.gt (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "m")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 1)))))) (.gt (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)),
    .or (.or (.or (.nint (.var "n")) (.ge (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.int 7) (.var "m")) (.app2 .mul (.int 4) (.var "n"))) (.int 4)))) (.gt (.int 0) (.app2 .add (.app2 .mul (.int 9) (.var "m")) (.app2 .mul (.int 5) (.app2 .add (.var "n") (.int 1)))))) (.gt (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0))]
  priority := 200091
  description := "RUBI 1.1.1.2 #12"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:12" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#12"

/-- RUBI 1.1.1.2 #13 -/
def listRule13 : CRule where
  id := "integration.rubi_1_1_1_2_r13"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))]
  independent := ["a", "b", "m", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .int (.var "n"),
    .or (.or (.nint (.var "n")) (.ge (.int 0) (.var "n"))) (.ge (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0))]
  priority := 200092
  description := "RUBI 1.1.1.2 #13"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:13" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#13"

/-- RUBI 1.1.1.2 #14 -/
def listRule14 : CRule where
  id := "integration.rubi_1_1_1_2_r14"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))]
  independent := ["a", "b", "m", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)),
    .ne (.var "m") (.int (-1)),
    .or (.or (.ge (.var "m") (.int (-1))) (.ge (.var "n") (.int (-1)))) (.ne (.var "a") (.int 0)),
    .or (.or (.or (.or (.ge (.var "m") (.int (-1))) (.ge (.var "n") (.int (-1)))) (.eq (.var "c") (.int 0))) (.ge (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0))) (.nint (.var "n"))]
  priority := 200093
  description := "RUBI 1.1.1.2 #14"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:14" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#14"

/-- RUBI 1.1.1.2 #38 -/
def listRule38 : CRule where
  id := "integration.rubi_1_1_1_2_r38"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:38"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2))) (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.var "d") (.int (-1)))) (.app1 .arctan (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app1 .ln (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app1 .ln (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200105
  description := "RUBI 1.1.1.2 #38"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:38" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#38"

/-- RUBI 1.1.1.2 #39 -/
def listRule39 : CRule where
  id := "integration.rubi_1_1_1_2_r39"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:39"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.var "d") (.int (-1)))) (.app1 .arctan (.app2 .add (.app2 .mul (.int 1) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))))) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app1 .ln (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app1 .ln (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.int 1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200106
  description := "RUBI 1.1.1.2 #39"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:39" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#39"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.1.2 #33 -/
def rule51 : CRule where
  id := "integration.rubi_1_1_1_2_r33"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:33"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["a", "b", "u0", "u1", "m", "c", "d", "n"]
  conditions := [.ne (.var "u0") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 200085
  description := "RUBI 1.1.1.2 #33"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:33" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#33"

end

end OSR.Rubi.S1_1_1_2
