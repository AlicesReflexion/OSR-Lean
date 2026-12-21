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
public import OSR.Toolkit.Statements.LinearParts
public import OSR.Toolkit.Statements.PolynomialEndpoints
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

/-! # Rubi section 1.1.1.1: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_1

section
open OSR OSR.Calculus Filter Topology

def rule15 : CRule where
  id := "integration.release4173_1_1_1_1_r15"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:15"
  shape := .antideriv
  x := "x"
  body := .app2 .mul (.var "a") (.pow (.var "x") (.int (-1)))
  result := .app2 .mul (.var "a") (.app1 .ln (.var "x"))
  independent := ["a"]
  conditions := []
  priority := 14
  description := "Constant-weight reciprocal primitive."
  provenance := { method := .derived, sources := [{ name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#15", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

def rule16 : CRule where
  id := "integration.release4173_1_1_1_1_r16"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:16"
  shape := .antideriv
  x := "x"
  body := .app2 .mul (.var "a") (.pow (.var "x") (.var "m"))
  result := .app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .add (.var "m") (.int (1))) (.int (-1)))
  independent := ["a", "m"]
  conditions := [.ne (.var "m") (.int (-1))]
  priority := 15
  description := "Constant-weight monomial primitive."
  provenance := { method := .derived, sources := [{ name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#16", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

def rule23 : CRule where
  id := "integration.release4173_1_1_1_1_r23"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:23"
  shape := .antideriv
  x := "x"
  body := .app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))
  result := .app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))
  independent := ["a", "b", "c", "m"]
  conditions := [.ne (.var "m") (.int (-1))]
  priority := 17
  description := "Constant-weight affine power primitive."
  provenance := { method := .derived, sources := [{ name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#23", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end

section
open OSR OSR.Calculus

def rule2 : CRule where
  id := "integration.release4173_1_1_1_1_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:2"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "p")))]
  conditions := [.eq (.var "a") (.int (0))]
  independent := ["a", "b", "n", "p", "u"]
  priority := 1
  description := "Normalize a binomial or a quotient while carrying its common weight through the residual primitive."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule3 : CRule where
  id := "integration.release4173_1_1_1_1_r3"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:3"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.var "a") (.var "p")))]
  conditions := [.eq (.var "b") (.int (0))]
  independent := ["a", "b", "n", "p", "u"]
  priority := 2
  description := "Normalize a binomial or a quotient while carrying its common weight through the residual primitive."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#3", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule4 : CRule where
  id := "integration.release4173_1_1_1_1_r4"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:4"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.var "p")))]
  conditions := [.eq (.var "j") (.app2 .mul (.int (2)) (.var "n")), .eq (.var "a") (.int (0))]
  independent := ["a", "b", "c", "j", "n", "p", "u"]
  priority := 3
  description := "Normalize a binomial or a quotient while carrying its common weight through the residual primitive."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#4", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule5 : CRule where
  id := "integration.release4173_1_1_1_1_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:5"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.var "p")))]
  conditions := [.eq (.var "j") (.app2 .mul (.int (2)) (.var "n")), .eq (.var "b") (.int (0))]
  independent := ["a", "b", "c", "j", "n", "p", "u"]
  priority := 4
  description := "Normalize a binomial or a quotient while carrying its common weight through the residual primitive."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule6 : CRule where
  id := "integration.release4173_1_1_1_1_r6"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:6"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))]
  conditions := [.eq (.var "j") (.app2 .mul (.int (2)) (.var "n")), .eq (.var "c") (.int (0))]
  independent := ["a", "b", "c", "j", "n", "p", "u"]
  priority := 5
  description := "Normalize a binomial or a quotient while carrying its common weight through the residual primitive."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#6", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rule9 : CRule where
  id := "integration.release4173_1_1_1_1_r9"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:9"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.var "u") (.pow (.var "x") (.var "m"))) (.pow (.app2 .mul (.var "a") (.var "x")) (.var "p"))
  result := .app2 .mul (.app2 .mul (.int (1)) (.pow (.pow (.var "a") (.var "m")) (.int (-1)))) (.var "I1")
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.var "m") (.var "p"))))]
  conditions := [.int (.var "m")]
  independent := ["a", "m", "p", "u"]
  priority := 8
  description := "Shift powers and cancel correlated affine factors in a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#9", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule14 : CRule where
  id := "integration.release4173_1_1_1_1_r14"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:14"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.var "u") (.pow (.app2 .mul (.app2 .mul (.var "v") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "mm"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n2")))) (.var "m"))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "v") (.pow (.var "c") (.var "m"))) (.pow (.pow (.var "a") (.app2 .mul (.int (2)) (.var "m"))) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n")))) (.var "m"))) (.var "p")))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int (2))) (.var "c")) (.app2 .mul (.pow (.var "a") (.int (2))) (.var "d"))) (.int (0)), .int (.var "m"), .int (.var "mm"), .eq (.app2 .add (.var "m") (.var "mm")) (.int (0))]
  independent := ["a", "b", "c", "d", "m", "mm", "n", "n2", "p", "u", "v"]
  priority := 13
  description := "Shift powers and cancel correlated affine factors in a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#14", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule29 : CRule where
  id := "integration.release4173_1_1_1_1_r29"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:29"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "p")) (.pow (.pow (.var "x") (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p")))))]
  conditions := []
  independent := ["a", "m", "n", "p"]
  priority := 200022
  description := "Rubi 4.17.3.0 1.1.1.1 #29"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#29", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule34 : CRule where
  id := "integration.release4173_1_1_1_1_r34"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:34"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "j"))) (.var "q"))) (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "k"))) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "j"))) (.var "q"))) (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "k"))) (.var "r"))) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.app2 .add (.app2 .mul (.var "i") (.var "p")) (.app2 .mul (.var "j") (.var "q"))) (.app2 .mul (.var "k") (.var "r")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "i") (.var "p"))) (.app2 .mul (.var "j") (.var "q"))) (.app2 .mul (.var "k") (.var "r"))))))]
  conditions := []
  independent := ["a", "b", "c", "d", "i", "j", "k", "m", "p", "q", "r", "u"]
  priority := 28
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#34", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule35 : CRule where
  id := "integration.release4173_1_1_1_1_r35"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:35"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "j"))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "j"))) (.var "q"))) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.app2 .mul (.var "i") (.var "p")) (.app2 .mul (.var "j") (.var "q")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "i") (.var "p"))) (.app2 .mul (.var "j") (.var "q"))))))]
  conditions := []
  independent := ["a", "b", "c", "i", "j", "m", "p", "q", "u"]
  priority := 200028
  description := "Rubi 4.17.3.0 1.1.1.1 #35"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#35", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule38 : CRule where
  id := "integration.release4173_1_1_1_1_r38"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:38"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.var "p"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "q"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "k"))) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.var "p")) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "q"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "k"))) (.var "r"))) (.pow (.pow (.var "x") (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.app2 .mul (.var "n") (.var "q"))) (.app2 .mul (.var "k") (.var "r")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.var "x") (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.app2 .mul (.var "n") (.var "q"))) (.app2 .mul (.var "k") (.var "r"))))))]
  conditions := []
  independent := ["a", "b", "c", "k", "m", "n", "p", "q", "r", "u"]
  priority := 200031
  description := "Rubi 4.17.3.0 1.1.1.1 #38"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#38", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

def listRule4_linearPowerConstant : CRule where
  id := "integration.linear_power_constant"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m:4"
  shape := .antideriv
  x := "x"
  body := .pow (Toolkit.Statements.linearParts_affine "a" "b") (.var "m")
  result := .app2 .mul (.var "x") Toolkit.Statements.constantPower
  independent := ["a", "b", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .eq (.var "b") (.int 0)]
  priority := 80
  description := "RUBI 1.1.1.1: constant linear power when b=0"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m:4"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#4"}]}

def rule23_constant : CRule where
  id := "integration.release4173_1_1_1_1_r23_constant"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:23"
  shape := .antideriv
  x := "x"
  body := .app2 .mul (.var "c") (.pow (Toolkit.Statements.linearParts_affine "a" "b") (.var "m"))
  result := .app2 .mul (.var "x") (.app2 .mul (.var "c") Toolkit.Statements.constantPower)
  independent := ["a", "b", "c", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .eq (.var "b") (.int 0)]
  priority := 17
  description := "RUBI 1.1.1.1: constant linear power when b=0"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#23"}]}

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationRec172 OSR.IntegrationFindings Filter Topology

def Helpers.linear : String := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m"

/-- `Int[1/x, x] := Log[x]`, converted as `1 · x^(-1)`. -/
def listRule1 : CRule where
  id := "integration.reciprocal"; legacyId := some s!"{Helpers.linear}:1"; shape := .antideriv
  x := "x"; body := Toolkit.Statements.Helpers.integration_mul (.int 1) (Toolkit.Statements.Helpers.integration_inv Toolkit.Statements.Helpers.integration_x); result := Toolkit.Statements.Helpers.integration_ln Toolkit.Statements.Helpers.integration_x; priority := 10
  description := "Antiderivative of 1/x"
  provenance := Toolkit.Statements.Helpers.integration_migrated s!"{Helpers.linear}:1" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#1"

/-- `Int[a, x] := a x` for `a` free of `x`. -/
def rule30 : CRule where
  id := "integration.constant"; legacyId := some s!"{Toolkit.Statements.Helpers.simplification}:8"; shape := .antideriv
  x := "x"; body := Toolkit.Statements.Helpers.integration_v "a"; result := Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_v "a") Toolkit.Statements.Helpers.integration_x
  independent := ["a"]; priority := 50
  description := "Antiderivative of a constant"
  provenance := Toolkit.Statements.Helpers.integration_migrated s!"{Toolkit.Statements.Helpers.simplification}:8" "9 Miscellaneous/9.1 Integrand simplification rules.m#8"

/-- `Int[x^m, x] := x^(m+1)/(m+1)` for `m ≠ -1`. -/
def listRule2 : CRule where
  id := "integration.power"; legacyId := some s!"{Helpers.linear}:2"; shape := .antideriv
  x := "x"; body := .pow Toolkit.Statements.Helpers.integration_x (Toolkit.Statements.Helpers.integration_v "m")
  result := Toolkit.Statements.Helpers.integration_mul (.pow Toolkit.Statements.Helpers.integration_x (Toolkit.Statements.Helpers.succ "m")) (Toolkit.Statements.Helpers.integration_inv (Toolkit.Statements.Helpers.succ "m"))
  independent := ["m"]; conditions := [Toolkit.Statements.Helpers.neMinusOne "m"]; priority := 70
  description := "Power rule for antiderivatives"
  provenance := Toolkit.Statements.Helpers.integration_migrated s!"{Helpers.linear}:2" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#2"

/-- `Int[(a + b x)^m, x] := (a + b x)^(m+1)/(b (m+1))` for `m ≠ -1`. -/
def listRule4_linearPower : CRule where
  id := "integration.linear_power"; legacyId := some s!"{Helpers.linear}:4"; shape := .antideriv
  x := "x"; body := .pow (Toolkit.Statements.Helpers.integration_add (Toolkit.Statements.Helpers.integration_v "a") (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_v "b") Toolkit.Statements.Helpers.integration_x)) (Toolkit.Statements.Helpers.integration_v "m")
  result := Toolkit.Statements.Helpers.integration_mul (.pow (Toolkit.Statements.Helpers.integration_add (Toolkit.Statements.Helpers.integration_v "a") (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_v "b") Toolkit.Statements.Helpers.integration_x)) (Toolkit.Statements.Helpers.succ "m")) (Toolkit.Statements.Helpers.integration_inv (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_v "b") (Toolkit.Statements.Helpers.succ "m")))
  independent := ["a", "b", "m"]; conditions := [Toolkit.Statements.Helpers.neMinusOne "m"]; priority := 80
  description := "Antiderivative of a power of a linear function"
  provenance := Toolkit.Statements.Helpers.integration_migrated s!"{Helpers.linear}:4" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#4"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.1.1 #11 -/
def rule11 : CRule where
  id := "integration.release4173_1_1_1_1_r11"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.app2 .mul (.var "p") (.var "r"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "r"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))))]
  independent := ["u", "e", "m", "a", "r", "b", "s", "p"]
  conditions := [.int (.var "p"),
    .or (.int (.app2 .mul (.var "p") (.var "r"))) (.gt (.var "e") (.int 0)),
    .gt (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r"))) (.int 0)]
  priority := 200009
  description := "Rubi 4.17.3.0 1.1.1.1 #11"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#11"

/-- Rubi 4.17.3.0 1.1.1.1 #12 -/
def rule12 : CRule where
  id := "integration.release4173_1_1_1_1_r12"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "t")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.app2 .mul (.var "p") (.var "r"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "r"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))))]
  independent := ["u", "e", "m", "a", "r", "b", "s", "c", "t", "p"]
  conditions := [.int (.var "p"),
    .or (.int (.app2 .mul (.var "p") (.var "r"))) (.gt (.var "e") (.int 0)),
    .gt (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r"))) (.int 0),
    .gt (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r"))) (.int 0)]
  priority := 200010
  description := "Rubi 4.17.3.0 1.1.1.1 #12"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#12"

/-- Rubi 4.17.3.0 1.1.1.1 #13 -/
def rule13 : CRule where
  id := "integration.release4173_1_1_1_1_r13"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "t")))) (.app2 .mul (.var "d") (.pow (.var "x") (.var "q")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.app2 .mul (.var "p") (.var "r"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "r"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))))]
  independent := ["u", "e", "m", "a", "r", "b", "s", "c", "t", "d", "q", "p"]
  conditions := [.int (.var "p"),
    .or (.int (.app2 .mul (.var "p") (.var "r"))) (.gt (.var "e") (.int 0)),
    .gt (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r"))) (.int 0),
    .gt (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r"))) (.int 0),
    .gt (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "r"))) (.int 0)]
  priority := 200011
  description := "Rubi 4.17.3.0 1.1.1.1 #13"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#13"

/-- Rubi 4.17.3.0 1.1.1.1 #25 -/
def rule25 : CRule where
  id := "integration.release4173_1_1_1_1_r25"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:25"
  shape := .antideriv; x := "x"
  body := (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.int (-1)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.int (-1)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.int (-1))))
  independent := ["a", "p"]
  conditions := [.nint (.var "p")]
  priority := 200018
  description := "Rubi 4.17.3.0 1.1.1.1 #25"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#25"

/-- Rubi 4.17.3.0 1.1.1.1 #26 -/
def rule26 : CRule where
  id := "integration.release4173_1_1_1_1_r26"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:26"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "p")) (.pow (.pow (.var "x") (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.app2 .mul (.var "n") (.var "p"))))]
  independent := ["a", "n", "p"]
  conditions := [.nint (.var "p")]
  priority := 200019
  description := "Rubi 4.17.3.0 1.1.1.1 #26"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#26"

/-- Rubi 4.17.3.0 1.1.1.1 #27 -/
def rule27 : CRule where
  id := "integration.release4173_1_1_1_1_r27"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:27"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "n") (.pow (.var "a") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "p")) (.app2 .mul (.int (-1)) (.int 1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "a", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))]
  priority := 200020
  description := "Rubi 4.17.3.0 1.1.1.1 #27"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#27"

/-- Rubi 4.17.3.0 1.1.1.1 #28 -/
def rule28 : CRule where
  id := "integration.release4173_1_1_1_1_r28"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "a") (.app2 .mul (.var "m") (.pow (.var "n") (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.var "m") (.pow (.var "n") (.int (-1)))))))]
  independent := ["m", "a", "n", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.var "n") (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.app2 .mul (.var "p") (.var "m")) (.pow (.var "n") (.int (-1))))]
  priority := 200021
  description := "Rubi 4.17.3.0 1.1.1.1 #28"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#28"

/-- Rubi 4.17.3.0 1.1.1.1 #37 -/
def rule37 : CRule where
  id := "integration.release4173_1_1_1_1_r37"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p")) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .mul (.var "i") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.var "i") (.var "p"))))))]
  independent := ["u", "a", "m", "b", "i", "p"]
  conditions := [.nint (.var "p")]
  priority := 200030
  description := "Rubi 4.17.3.0 1.1.1.1 #37"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#37"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.1.1 #24 -/
def rule24 : CRule where
  id := "integration.release4173_1_1_1_1_r24"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:24"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["c", "a", "b", "u0", "u1", "m"]
  conditions := [.or (.ne (.var "u0") (.int 0)) (.ne (.var "u1") (.int 1)),
    .ne (.var "u1") (.int 0)]
  priority := 200017
  description := "Rubi 4.17.3.0 1.1.1.1 #24"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#24"

/-- RUBI 1.1.1.1 #5 -/
def listRule5 : CRule where
  id := "integration.rubi_1_1_1_1_r5"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m:5"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.var "m"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["a", "b", "u0", "u1", "m"]
  conditions := [.or (.ne (.var "u0") (.int 0)) (.ne (.var "u1") (.int 1)),
    .ne (.var "u1") (.int 0)]
  priority := 200038
  description := "RUBI 1.1.1.1 #5"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m:5" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#5"

end

end OSR.Rubi.S1_1_1_1
