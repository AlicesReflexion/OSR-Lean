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
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rubi.C9.S9_1List.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.IntegrationRec37
public import OSR.Toolkit.MathlibImports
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

/-! # Rubi section 9.1List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S9_1List

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationRec172 OSR.IntegrationFindings Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **Counterexample.**  At `c = 0` the integrand `a (b + c x)` is defined
everywhere, but `(2 c)^(-1)` is not. -/
theorem constTimesLinear_not (I : Interp 𝕜) :
    ¬ AntiderivHolds I "x" listRule9_constantTimesLinear.body listRule9_constantTimesLinear.result := by
  refine not_antiderivHolds (fun _ => 0) 0 (Eventually.of_forall fun _ => ?_) ?_
  · simp [listRule9_constantTimesLinear, Defined]
  · intro h
    simp only [listRule9_constantTimesLinear, Defined, eval, Interp.toInt?_cast] at h
    simp at h

/-- counterexample: at c = 0 the integrand a (b + c x) is defined everywhere, but (2 c)^(-1) is not (Lean theorems constTimesLinear_counterexample_real and constTimesLinear_counterexample_complex). The rule needs c ≠ 0, which this migration does not add. -/
theorem listRule9_constantTimesLinear_counterexample_real : ¬ listRule9_constantTimesLinear.Holds .real :=
  fun h => constTimesLinear_not Interp.real (antiderivHoldsUnder_nil.1 h)

/-- counterexample: at c = 0 the integrand a (b + c x) is defined everywhere, but (2 c)^(-1) is not (Lean theorems constTimesLinear_counterexample_real and constTimesLinear_counterexample_complex). The rule needs c ≠ 0, which this migration does not add. -/
theorem listRule9_constantTimesLinear_counterexample_complex : ¬ listRule9_constantTimesLinear.Holds .complex :=
  fun h => constTimesLinear_not Interp.complex (antiderivHoldsUnder_nil.1 h)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 9.1 #9 when 2 c ≠ 0 -/
def listRule9_constantTimesLinearNondegenerate : CRule where
  id := "integration.constant_times_linear_nondegenerate"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.var "a") (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))
  independent := ["a", "b", "c"]
  conditions := [.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 7010
  description := "RUBI 9.1 #9 when 2 c ≠ 0"
  provenance := Toolkit.Helpers.integrationRec37_migrated "rubi:9 Miscellaneous/9.1 Integrand simplification rules:9" "9 Miscellaneous/9.1 Integrand simplification rules.m#9"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **9.1 #9** with `2 c ≠ 0`. -/
theorem constTimesLinearNondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" listRule9_constantTimesLinearNondegenerate.conditions listRule9_constantTimesLinearNondegenerate.body
      listRule9_constantTimesLinearNondegenerate.result := by
  intro env hc t hF
  have hc2 : (2 : 𝕜) * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))
      (by simp [listRule9_constantTimesLinearNondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hE : ∀ w, eval I (Function.update env "x" w) listRule9_constantTimesLinearNondegenerate.result =
      env "a" * (env "b" + env "c" * w) ^ 2 * (2 * env "c")⁻¹ := by
    intro w
    simp [listRule9_constantTimesLinearNondegenerate, eval, Toolkit.integrationRec37_toInt?_two, Toolkit.integrationRec37_toInt?_neg_one]
  refine ⟨Eventually.of_forall fun w => ?_, ?_⟩
  · simp [listRule9_constantTimesLinearNondegenerate, Defined, eval, Toolkit.integrationRec37_toInt?_two, Toolkit.integrationRec37_toInt?_neg_one, hc2]
  · rw [show (fun w => eval I (Function.update env "x" w) listRule9_constantTimesLinearNondegenerate.result) =
        fun w => env "a" * (env "b" + env "c" * w) ^ 2 * (2 * env "c")⁻¹ from funext hE]
    refine ((((((hasDerivAt_id' t).const_mul (env "c")).const_add (env "b")).pow 2).const_mul
      (env "a")).mul_const _).congr_deriv ?_
    have hc0 : env "c" ≠ 0 := right_ne_zero_of_mul hc2
    have h20 : (2 : 𝕜) ≠ 0 := left_ne_zero_of_mul hc2
    simp [listRule9_constantTimesLinearNondegenerate, eval]
    field_simp

theorem listRule9_constantTimesLinearNondegenerate_real : listRule9_constantTimesLinearNondegenerate.Holds .real :=
  constTimesLinearNondeg_holds Interp.real

theorem listRule9_constantTimesLinearNondegenerate_complex : listRule9_constantTimesLinearNondegenerate.Holds .complex :=
  constTimesLinearNondeg_holds Interp.complex

end

end OSR.Rubi.S9_1List
