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
public import OSR.Handoff.BinomialOpen
public import OSR.Handoff.BinomialPrimitive
public import OSR.Handoff.BoundsHyperbolicDeriv
public import OSR.Handoff.CalculusLogCut
public import OSR.Handoff.Final322LateAlgebra
public import OSR.Handoff.Final322Mobius
public import OSR.Handoff.FinalAlgSupport
public import OSR.Handoff.FinalInverseLocal
public import OSR.Handoff.FinalInverseSupport
public import OSR.Handoff.FinalRadicalChart
public import OSR.Handoff.FinalRadicalDouble
public import OSR.Handoff.FinalSubst
public import OSR.Handoff.HyperbolicRepairDeriv
public import OSR.Handoff.HyperbolicRepairSolve
public import OSR.Handoff.Lp37LogBoundary
public import OSR.Handoff.Lp41HyperAngles
public import OSR.Handoff.Lp41ShiftedPower
public import OSR.Handoff.Lp42OddWeight
public import OSR.Handoff.Lp42SquareSubstitution
public import OSR.Handoff.Lp45ElementaryPowers
public import OSR.Handoff.Lp45RepeatedQuadraticKernel
public import OSR.Handoff.Lp46AlgebraKernels
public import OSR.Handoff.Lp46ElementarySlopes
public import OSR.Handoff.Lp46LogChain
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Handoff.Lp48AlgebraKernels
public import OSR.Handoff.Lp49AlgebraKernels
public import OSR.Handoff.Lp52LogKernel
public import OSR.Handoff.Lp52LogScale
public import OSR.Handoff.Lp52LogWeights
public import OSR.Handoff.Next2ArcoshDomain
public import OSR.Handoff.Next2HyperSupport
public import OSR.Handoff.Next2Rubi676Support
public import OSR.Handoff.NextInvLocal
public import OSR.Handoff.NextInvPowers
public import OSR.Handoff.NextInvSupport
public import OSR.Handoff.NextOosSupport
public import OSR.Handoff.ReauthRealDerivatives
public import OSR.Handoff.SourceComplexWitness
public import OSR.Handoff.Trig4142Primitive
public import OSR.Handoff.Trig4Support
public import OSR.Handoff.TrigComplexPrimitive
public import OSR.Handoff.TrigPowerShift
public import OSR.Handoff.TrigRecThree
public import OSR.Handoff.TrinomialSupport
public import OSR.Handoff.WeightedTrinomial
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.IntegrationRec172
public import OSR.RecLin
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Statements.Integration
public import OSR.Toolkit.Statements.IntegrationRec
public import OSR.Toolkit.Statements.IntegrationRec195
public import OSR.Toolkit.Statements.IntegrationRec6
public import OSR.Toolkit.Syntax.Lp46AlgebraWitnesses
public import OSR.Toolkit.Syntax.Lp47AlgebraWitnesses
public import OSR.Toolkit.Syntax.Lp48AlgebraWitnesses
public import OSR.Toolkit.Syntax.Lp49AlgebraWitnesses
public import OSR.Toolkit.Syntax.Lp50AlgebraWitnesses
public import OSR.Toolkit.Syntax.Lp51AlgebraWitnesses
public import OSR.Toolkit.Syntax.Lp52AlgebraBounds
public import OSR.Toolkit.Syntax.NextMiscVacuous
public import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.1: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_1_1

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationRec172 OSR.IntegrationFindings Filter Topology

def Helpers.integration_logPow : String := "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p"

/-- `Int[Log[c x^n], x] := x Log[c x^n] - n x`. -/
def rule1 : CRule where
  id := "integration.log_monomial"; legacyId := some s!"{Helpers.integration_logPow}:1"; shape := .antideriv
  x := "x"; body := Toolkit.Statements.Helpers.logCxn "c" "n"
  result := Toolkit.Statements.Helpers.integration_add (Toolkit.Statements.Helpers.integration_mul Toolkit.Statements.Helpers.integration_x (Toolkit.Statements.Helpers.logCxn "c" "n")) (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_mul (.int (-1)) (Toolkit.Statements.Helpers.integration_v "n")) Toolkit.Statements.Helpers.integration_x)
  independent := ["c", "n"]; priority := 20
  description := "Antiderivative of log(c x^n)"
  provenance := Toolkit.Statements.Helpers.integration_migrated s!"{Helpers.integration_logPow}:1" "3 Logarithms/3.1.1 (a+b log(c x^n))^p.m#1"

end

section
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec_logPow : String := "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p"

/-- `a + b log(c x^n)`. -/
abbrev Helpers.logLin : Expr := Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "a") (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "b") (Toolkit.Statements.Helpers.integrationRec_ln (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_v "c") (.pow Toolkit.Statements.Helpers.integrationRec_x (Toolkit.Statements.Helpers.integrationRec_v "n")))))

/-- `Int[(a + b Log[c x^n])^p, x] := x (a + b Log[c x^n])^p
- b n p Int[(a + b Log[c x^n])^(p - 1), x]` for `p > 0` and `2 p ∈ ℤ`. -/
def rule2 : CRule where
  id := "integration.log_linear_power"; legacyId := some s!"{Helpers.integrationRec_logPow}:2"; shape := .antiderivRec
  x := "x"; body := .pow Helpers.logLin (Toolkit.Statements.Helpers.integrationRec_v "p")
  result := Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_mul Toolkit.Statements.Helpers.integrationRec_x (.pow Helpers.logLin (Toolkit.Statements.Helpers.integrationRec_v "p")))
    (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_mul (Toolkit.Statements.Helpers.integrationRec_mul (.int (-1)) (Toolkit.Statements.Helpers.integrationRec_v "b")) (Toolkit.Statements.Helpers.integrationRec_v "n")) (Toolkit.Statements.Helpers.integrationRec_v "p")) (Toolkit.Statements.Helpers.integrationRec_v "I1"))
  integrals := [("I1", .pow Helpers.logLin (Toolkit.Statements.Helpers.integrationRec_add (Toolkit.Statements.Helpers.integrationRec_v "p") (Toolkit.Statements.Helpers.integrationRec_mul (.int (-1)) (.int 1))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.gt (Toolkit.Statements.Helpers.integrationRec_v "p") (.int 0), .int (Toolkit.Statements.Helpers.integrationRec_mul (.int 2) (Toolkit.Statements.Helpers.integrationRec_v "p"))]; priority := 210
  description := "Reduction of (a + b log(c x^n))^p"
  provenance := Toolkit.Statements.Helpers.integrationRec_migrated s!"{Helpers.integrationRec_logPow}:2" "3 Logarithms/3.1.1 (a+b log(c x^n))^p.m#2"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.1.1 #6 -/
def rule6 : CRule where
  id := "integration.rubi_3_1_1_r6"; legacyId := some "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .mul (.var "x") (.pow (.var "n") (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))))]
  substs := [("I1", (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))]
  independent := ["a", "b", "c", "n", "p"]
  priority := 19323
  description := "RUBI 3.1.1 #6"
  provenance := Toolkit.Statements.Helpers.integrationRec195_migrated "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:6" "3 Logarithms/3.1.1 (a+b log(c x^n))^p.m#6"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.1.1 #3 -/
def rule3 : CRule where
  id := "integration.rubi_3_1_1_r3"; legacyId := some "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:3"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .int (.app2 .mul (.int 2) (.var "p"))]
  priority := 2060
  description := "RUBI 3.1.1 #3"
  provenance := Toolkit.Statements.Helpers.integrationRec6_migrated "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:3" "3 Logarithms/3.1.1 (a+b log(c x^n))^p.m#3"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 3.1.1 #5 -/
def rule5 : CRule where
  id := "integration.rubi_3_1_1_r5"; legacyId := some "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "n") (.pow (.var "c") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .mul (.var "x") (.pow (.var "n") (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))))]
  substs := [("I1", (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))]
  priority := 203436
  description := "RUBI 3.1.1 #5"
  provenance := migrated "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:5" "3 Logarithms/3.1.1 (a+b log(c x^n))^p.m#5"

end

end OSR.Rubi.S3_1_1
