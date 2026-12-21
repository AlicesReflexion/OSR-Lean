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

/-! # Rubi section 9.1List: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S9_1List

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationRec172 OSR.IntegrationFindings Filter Topology

/-- `Int[a (b + c x), x] := a (b + c x)^2/(2 c)`. -/
def listRule9_constantTimesLinear : CRule where
  id := "integration.constant_times_linear"; legacyId := some s!"{Toolkit.Statements.Helpers.simplification}:9"
  shape := .antideriv; x := "x"
  body := Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_v "a") (Toolkit.Statements.Helpers.integration_add (Toolkit.Statements.Helpers.integration_v "b") (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_v "c") Toolkit.Statements.Helpers.integration_x))
  result := Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_v "a") (.pow (Toolkit.Statements.Helpers.integration_add (Toolkit.Statements.Helpers.integration_v "b") (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_v "c") Toolkit.Statements.Helpers.integration_x)) (.int 2)))
    (Toolkit.Statements.Helpers.integration_inv (Toolkit.Statements.Helpers.integration_mul (.int 2) (Toolkit.Statements.Helpers.integration_v "c")))
  independent := ["a", "b", "c"]; priority := 60
  description := "Antiderivative of a constant times a linear function"
  provenance := Toolkit.Statements.Helpers.integration_migrated s!"{Toolkit.Statements.Helpers.simplification}:9" "9 Miscellaneous/9.1 Integrand simplification rules.m#9"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 9.1 #25 -/
def listRule25 : CRule where
  id := "integration.rubi_9_1_r25"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "j")))) (.var "p")))
  result := (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int (-1)))) (.var "m")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.int (-1)) (.var "m")))))]
  independent := ["u", "a", "b", "n", "m", "c", "d", "j", "p"]
  conditions := [.eq (.var "j") (.app2 .mul (.int 2) (.var "n")),
    .eq (.var "p") (.app2 .mul (.int (-1)) (.var "m")),
    .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0),
    .gt (.var "a") (.int 0),
    .gt (.int 0) (.var "d")]
  priority := 208099
  description := "RUBI 9.1 #25"
  provenance := migrated "rubi:9 Miscellaneous/9.1 Integrand simplification rules:25" "9 Miscellaneous/9.1 Integrand simplification rules.m#25"

/-- RUBI 9.1 #26 -/
def listRule26 : CRule where
  id := "integration.rubi_9_1_r26"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.var "x"))) (.app2 .mul (.int 2) (.var "p"))) (.pow (.pow (.var "c") (.var "p")) (.int (-1))))))]
  independent := ["u", "a", "b", "c", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p")]
  priority := 208100
  description := "RUBI 9.1 #26"
  provenance := migrated "rubi:9 Miscellaneous/9.1 Integrand simplification rules:26" "9 Miscellaneous/9.1 Integrand simplification rules.m#26"

/-- RUBI 9.1 #27 -/
def listRule27 : CRule where
  id := "integration.rubi_9_1_r27"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "c") (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["u", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p")]
  priority := 208101
  description := "RUBI 9.1 #27"
  provenance := migrated "rubi:9 Miscellaneous/9.1 Integrand simplification rules:27" "9 Miscellaneous/9.1 Integrand simplification rules.m#27"

end

end OSR.Rubi.S9_1List
