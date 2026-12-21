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
public import OSR.Decide
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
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
public import OSR.Rubi.C1.S1_1_1_1.Proofs1
public import OSR.Rubi.C4.S4_7.Lemmas
public import OSR.Rubi.C4.S4_7_8.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Integration
public import OSR.Toolkit.IntegrationRec26
public import OSR.Toolkit.IntegrationRec27
public import OSR.Toolkit.IntegrationRec3
public import OSR.Toolkit.IntegrationRec7
public import OSR.Toolkit.IntegrationRec95
public import OSR.Toolkit.LocalSimp.ComplexSourcesC
public import OSR.Toolkit.LocalSimp.Lp37LogCut
public import OSR.Toolkit.Lp37LogCut
public import OSR.Toolkit.Lp38Resonance
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section4_7StatedCounterexamplesMore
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

/-! # Rubi section 4.7.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_8

section
attribute [local simp] _root_.OSR.Toolkit.complexSourcesC_intAtP9 _root_.OSR.Toolkit.complexSourcesC_intAtP8 _root_.OSR.Toolkit.complexSourcesC_intAtP7 _root_.OSR.Toolkit.complexSourcesC_intAtP6 _root_.OSR.Toolkit.complexSourcesC_intAtP5 _root_.OSR.Toolkit.complexSourcesC_intAtP4 _root_.OSR.Toolkit.complexSourcesC_intAtP3 _root_.OSR.Toolkit.complexSourcesC_intAtP2 _root_.OSR.Toolkit.complexSourcesC_intAtP14 _root_.OSR.Toolkit.complexSourcesC_intAtP13 _root_.OSR.Toolkit.complexSourcesC_intAtP12 _root_.OSR.Toolkit.complexSourcesC_intAtP11 _root_.OSR.Toolkit.complexSourcesC_intAtP10 _root_.OSR.Toolkit.complexSourcesC_intAtP1 _root_.OSR.Toolkit.complexSourcesC_intAtP0 _root_.OSR.Toolkit.complexSourcesC_intAtN9 _root_.OSR.Toolkit.complexSourcesC_intAtN8 _root_.OSR.Toolkit.complexSourcesC_intAtN7 _root_.OSR.Toolkit.complexSourcesC_intAtN6 _root_.OSR.Toolkit.complexSourcesC_intAtN5 _root_.OSR.Toolkit.complexSourcesC_intAtN4 _root_.OSR.Toolkit.complexSourcesC_intAtN3 _root_.OSR.Toolkit.complexSourcesC_intAtN2 _root_.OSR.Toolkit.complexSourcesC_intAtN14 _root_.OSR.Toolkit.complexSourcesC_intAtN13 _root_.OSR.Toolkit.complexSourcesC_intAtN12 _root_.OSR.Toolkit.complexSourcesC_intAtN11 _root_.OSR.Toolkit.complexSourcesC_intAtN10 _root_.OSR.Toolkit.complexSourcesC_intAtN1 _root_.OSR.Toolkit.complexSourcesC_add_sinh_one_ne _root_.OSR.Toolkit.complexSourcesC_add_sin_one_ne _root_.OSR.Toolkit.complexSourcesC_add_cosh_one_ne _root_.OSR.Toolkit.complexSourcesC_add_cos_one_ne
open OSR OSR.Calculus Filter Topology

theorem nearNonzero {f : ℂ → ℂ} {t : ℂ} (hc : ContinuousAt f t) (h : f t ≠ 0) :
    ∀ᶠ w in 𝓝 t, f w ≠ 0 := hc.eventually_ne h

end

section
attribute [local simp] _root_.OSR.Toolkit.complexSourcesC_intAtP9 _root_.OSR.Toolkit.complexSourcesC_intAtP8 _root_.OSR.Toolkit.complexSourcesC_intAtP7 _root_.OSR.Toolkit.complexSourcesC_intAtP6 _root_.OSR.Toolkit.complexSourcesC_intAtP5 _root_.OSR.Toolkit.complexSourcesC_intAtP4 _root_.OSR.Toolkit.complexSourcesC_intAtP3 _root_.OSR.Toolkit.complexSourcesC_intAtP2 _root_.OSR.Toolkit.complexSourcesC_intAtP14 _root_.OSR.Toolkit.complexSourcesC_intAtP13 _root_.OSR.Toolkit.complexSourcesC_intAtP12 _root_.OSR.Toolkit.complexSourcesC_intAtP11 _root_.OSR.Toolkit.complexSourcesC_intAtP10 _root_.OSR.Toolkit.complexSourcesC_intAtP1 _root_.OSR.Toolkit.complexSourcesC_intAtP0 _root_.OSR.Toolkit.complexSourcesC_intAtN9 _root_.OSR.Toolkit.complexSourcesC_intAtN8 _root_.OSR.Toolkit.complexSourcesC_intAtN7 _root_.OSR.Toolkit.complexSourcesC_intAtN6 _root_.OSR.Toolkit.complexSourcesC_intAtN5 _root_.OSR.Toolkit.complexSourcesC_intAtN4 _root_.OSR.Toolkit.complexSourcesC_intAtN3 _root_.OSR.Toolkit.complexSourcesC_intAtN2 _root_.OSR.Toolkit.complexSourcesC_intAtN14 _root_.OSR.Toolkit.complexSourcesC_intAtN13 _root_.OSR.Toolkit.complexSourcesC_intAtN12 _root_.OSR.Toolkit.complexSourcesC_intAtN11 _root_.OSR.Toolkit.complexSourcesC_intAtN10 _root_.OSR.Toolkit.complexSourcesC_intAtN1 _root_.OSR.Toolkit.complexSourcesC_add_sinh_one_ne _root_.OSR.Toolkit.complexSourcesC_add_sin_one_ne _root_.OSR.Toolkit.complexSourcesC_add_cosh_one_ne _root_.OSR.Toolkit.complexSourcesC_add_cos_one_ne
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])

theorem realNonzero (x : ℂ) (h : x.re ≠ 0) : x ≠ 0 := by
  intro hz
  exact h (by simp [hz])

end

section
attribute [local simp] _root_.OSR.Toolkit.complexSourcesC_intAtP9 _root_.OSR.Toolkit.complexSourcesC_intAtP8 _root_.OSR.Toolkit.complexSourcesC_intAtP7 _root_.OSR.Toolkit.complexSourcesC_intAtP6 _root_.OSR.Toolkit.complexSourcesC_intAtP5 _root_.OSR.Toolkit.complexSourcesC_intAtP4 _root_.OSR.Toolkit.complexSourcesC_intAtP3 _root_.OSR.Toolkit.complexSourcesC_intAtP2 _root_.OSR.Toolkit.complexSourcesC_intAtP14 _root_.OSR.Toolkit.complexSourcesC_intAtP13 _root_.OSR.Toolkit.complexSourcesC_intAtP12 _root_.OSR.Toolkit.complexSourcesC_intAtP11 _root_.OSR.Toolkit.complexSourcesC_intAtP10 _root_.OSR.Toolkit.complexSourcesC_intAtP1 _root_.OSR.Toolkit.complexSourcesC_intAtP0 _root_.OSR.Toolkit.complexSourcesC_intAtN9 _root_.OSR.Toolkit.complexSourcesC_intAtN8 _root_.OSR.Toolkit.complexSourcesC_intAtN7 _root_.OSR.Toolkit.complexSourcesC_intAtN6 _root_.OSR.Toolkit.complexSourcesC_intAtN5 _root_.OSR.Toolkit.complexSourcesC_intAtN4 _root_.OSR.Toolkit.complexSourcesC_intAtN3 _root_.OSR.Toolkit.complexSourcesC_intAtN2 _root_.OSR.Toolkit.complexSourcesC_intAtN14 _root_.OSR.Toolkit.complexSourcesC_intAtN13 _root_.OSR.Toolkit.complexSourcesC_intAtN12 _root_.OSR.Toolkit.complexSourcesC_intAtN11 _root_.OSR.Toolkit.complexSourcesC_intAtN10 _root_.OSR.Toolkit.complexSourcesC_intAtN1 _root_.OSR.Toolkit.complexSourcesC_add_sinh_one_ne _root_.OSR.Toolkit.complexSourcesC_add_sin_one_ne _root_.OSR.Toolkit.complexSourcesC_add_cosh_one_ne _root_.OSR.Toolkit.complexSourcesC_add_cos_one_ne
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.S4_7_8.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

noncomputable def env_rubi_4_7_8_r20 : String → ℂ := (fun s => if s = "c" then (1 : ℂ) else if s = "p" then (-3 : ℂ) else 0)

/-- complex: counterexample at x=1 with c=1, p=-3, other parameters 0. The source conditions hold and the integrand is defined near x=1. A residual integrand is undefined at its substitution point (Lean theorem OSR.SourceComplex.rubi_4_7_8_r20_refuted_complex). -/
theorem rule24_counterexample_complex : ¬ rule24.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_7_8_r20 (1)
  · cnorm rule24 env_rubi_4_7_8_r20
  · source_complex_near rule24 env_rubi_4_7_8_r20
  · refine ⟨rule24.integrals[0]!, by simp [rule24], ?_⟩
    cnorm rule24 env_rubi_4_7_8_r20

noncomputable def env_rubi_4_7_8_r19 : String → ℂ := (fun s => if s = "c" then ((1 : ℂ) / 2) else if s = "d" then (1 : ℂ) else 0)

/-- complex: counterexample at x=1 with c=((1 : ℂ) / 2), d=1, other parameters 0. The source conditions hold and the integrand is defined near x=1. A residual integrand is undefined at its substitution point (Lean theorem OSR.SourceComplex.rubi_4_7_8_r19_refuted_complex). -/
theorem rule23_counterexample_complex : ¬ rule23.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_7_8_r19 (1)
  · cnorm rule23 env_rubi_4_7_8_r19
  · source_complex_near rule23 env_rubi_4_7_8_r19
  · refine ⟨rule23.integrals[0]!, by simp [rule23], ?_⟩
    cnorm rule23 env_rubi_4_7_8_r19

noncomputable def env_rubi_4_7_8_r10 : String → ℂ := (fun s => if s = "c" then (1 : ℂ) else 0)

/-- complex: counterexample at x=1 with c=1, other parameters 0. The source conditions hold and the integrand is defined near x=1. A residual integrand is undefined at its substitution point (Lean theorem OSR.SourceComplex.rubi_4_7_8_r10_refuted_complex). -/
theorem rule12_counterexample_complex : ¬ rule12.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_7_8_r10 (1)
  · cnorm rule12 env_rubi_4_7_8_r10
  · source_complex_near rule12 env_rubi_4_7_8_r10
  · refine ⟨rule12.integrals[0]!, by simp [rule12], ?_⟩
    cnorm rule12 env_rubi_4_7_8_r10

noncomputable def env_rubi_4_7_8_r9 : String → ℂ := (fun s => if s = "c" then (1 : ℂ) else 0)

/-- complex: counterexample at x=1 with c=1, other parameters 0. The source conditions hold and the integrand is defined near x=1. A residual integrand is undefined at its substitution point (Lean theorem OSR.SourceComplex.rubi_4_7_8_r9_refuted_complex). -/
theorem rule11_counterexample_complex : ¬ rule11.Holds .complex := by
  apply not_antiderivSubstHolds_integrand env_rubi_4_7_8_r9 (1)
  · cnorm rule11 env_rubi_4_7_8_r9
  · source_complex_near rule11 env_rubi_4_7_8_r9
  · refine ⟨rule11.integrals[0]!, by simp [rule11], ?_⟩
    cnorm rule11 env_rubi_4_7_8_r9

end

section
attribute [local simp] _root_.OSR.Toolkit.lp37LogCut_readP2 _root_.OSR.Toolkit.lp37LogCut_readP1 _root_.OSR.Toolkit.lp37LogCut_readP0 _root_.OSR.Toolkit.lp37LogCut_readM1
open OSR OSR.Calculus Filter Topology

theorem argDn : Complex.I/2 * (-((Real.pi:ℂ)*Complex.I)) = (Real.pi:ℂ)/2 := by
  rw [mul_neg,Toolkit.argUp,neg_neg]

noncomputable def sample2 (s : String) : ℂ := if s="a" ∨ s="m" then 0 else if s="b" then Complex.I / 2 else 1

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (e x)^m sin(d (a + b log(c x^n))), when b² d² e n² + e (m + 1)² ≠ 0 -/
def rule13_powerSinLogNondegenerate : CRule where
  id := "integration.power_sin_log_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))))
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9133
  description := "∫ (e x)^m sin(d (a + b log(c x^n))), when b² d² e n² + e (m + 1)² ≠ 0"
  provenance := Toolkit.Helpers.integrationRec95_migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:11" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#11"

end

section
attribute [local simp] _root_.OSR.Toolkit.lp37LogCut_readP2 _root_.OSR.Toolkit.lp37LogCut_readP1 _root_.OSR.Toolkit.lp37LogCut_readP0 _root_.OSR.Toolkit.lp37LogCut_readM1
open OSR OSR.Calculus Filter Topology

/-- counterexample: The source is defined near −1, but the boundary values of the proposed primitive above and below the branch cut differ. -/
theorem rule13_powerSinLogNondegenerate_counterexample_complex : ¬ rule13_powerSinLogNondegenerate.Holds .complex := by
  intro valid
  have guard : ∀ c ∈ rule13_powerSinLogNondegenerate.conditions, c.Holds Interp.complex sample2 := by
    norm_num [rule13_powerSinLogNondegenerate, Cond.Holds, Defined, eval, Interp.complex, sample2, div_pow, Complex.I_sq]
  have source : ∀ᶠ u in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update sample2 "x" u) rule13_powerSinLogNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with u hu
    norm_num [rule13_powerSinLogNondegenerate, Defined, eval, Interp.complex, sample2, hu]
  have hc := (valid sample2 guard _ source).2.continuousAt
  norm_num [rule13_powerSinLogNondegenerate, eval, Interp.complex, sample2, div_pow, Complex.I_sq] at hc
  let P (p : ℂ × ℂ) := p.1 * Complex.sin (Complex.I / 2 * p.2) * (4 / 3) + -(Complex.I / 2 * p.1 * Complex.cos (Complex.I / 2 * p.2) * (4 / 3))
  have eq := Toolkit.equal_cut_values P (by dsimp [P]; fun_prop) hc
  dsimp only [P] at eq
  norm_num [Toolkit.argUp,argDn, div_pow, Complex.I_sq, Complex.sin_pi_div_two, Complex.cos_pi_div_two] at eq

noncomputable def sample3 (s : String) : ℂ := if s="a" ∨ s="m" then 0 else if s="b" then Complex.I / 2 else 1

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (e x)^m cos(d (a + b log(c x^n))), when b² d² e n² + e (m + 1)² ≠ 0 -/
def rule14_powerCosLogNondegenerate : CRule where
  id := "integration.power_cos_log_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:12"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))))
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9134
  description := "∫ (e x)^m cos(d (a + b log(c x^n))), when b² d² e n² + e (m + 1)² ≠ 0"
  provenance := Toolkit.Helpers.integrationRec95_migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:12" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#12"

end

section
attribute [local simp] _root_.OSR.Toolkit.lp37LogCut_readP2 _root_.OSR.Toolkit.lp37LogCut_readP1 _root_.OSR.Toolkit.lp37LogCut_readP0 _root_.OSR.Toolkit.lp37LogCut_readM1
open OSR OSR.Calculus Filter Topology

/-- counterexample: The source is defined near −1, but the boundary values of the proposed primitive above and below the branch cut differ. -/
theorem rule14_powerCosLogNondegenerate_counterexample_complex : ¬ rule14_powerCosLogNondegenerate.Holds .complex := by
  intro valid
  have guard : ∀ c ∈ rule14_powerCosLogNondegenerate.conditions, c.Holds Interp.complex sample3 := by
    norm_num [rule14_powerCosLogNondegenerate, Cond.Holds, Defined, eval, Interp.complex, sample3, div_pow, Complex.I_sq]
  have source : ∀ᶠ u in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update sample3 "x" u) rule14_powerCosLogNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with u hu
    norm_num [rule14_powerCosLogNondegenerate, Defined, eval, Interp.complex, sample3, hu]
  have hc := (valid sample3 guard _ source).2.continuousAt
  norm_num [rule14_powerCosLogNondegenerate, eval, Interp.complex, sample3, div_pow, Complex.I_sq] at hc
  let P (p : ℂ × ℂ) := p.1 * Complex.cos (Complex.I / 2 * p.2) * (4 / 3) + Complex.I / 2 * p.1 * Complex.sin (Complex.I / 2 * p.2) * (4 / 3)
  have eq := Toolkit.equal_cut_values P (by dsimp [P]; fun_prop) hc
  dsimp only [P] at eq
  norm_num [Toolkit.argUp,argDn, div_pow, Complex.I_sq, Complex.sin_pi_div_two, Complex.cos_pi_div_two] at eq
  exact Complex.I_ne_zero (by linear_combination (3/4:ℂ)*eq)

end

section
open OSR OSR.Calculus Filter Topology

/-- The extra guard is the period of the complex exponential; no imaginary literal is needed. -/
def noMonodromy : Cond :=
  .or (.eq (.var "n") (.int 0))
    (.eq (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.const .pi)) (.app2 .mul (.var "b") (.var "d")))) (.int 1))

theorem trigMonomial (a b c d t : ℂ) (j : ℤ) (hy : c*t^j ≠ 0)
    (guard : j=0 ∨ Complex.exp (2*(Real.pi:ℂ)*(b*d))=1) :
    HasDerivAt (fun z => Complex.sin (d*(a+b*Complex.log (c*z^j))))
      (Complex.cos (d*(a+b*Complex.log (c*t^j)))*(d*(b*((j:ℂ)/t)))) t ∧
    HasDerivAt (fun z => Complex.cos (d*(a+b*Complex.log (c*z^j))))
      (-Complex.sin (d*(a+b*Complex.log (c*t^j)))*(d*(b*((j:ℂ)/t)))) t := by
  rcases guard with rfl | hg
  · simpa using And.intro (hasDerivAt_const t (Complex.sin (d*(a+b*Complex.log c))))
      (hasDerivAt_const t (Complex.cos (d*(a+b*Complex.log c))))
  by_cases hj : j=0
  · subst j
    simpa using And.intro (hasDerivAt_const t (Complex.sin (d*(a+b*Complex.log c))))
      (hasDerivAt_const t (Complex.cos (d*(a+b*Complex.log c))))
  have ht : t ≠ 0 := by rintro rfl; simp [zero_zpow j hj] at hy
  have hc : c ≠ 0 := by rintro rfl; simp at hy
  obtain ⟨k,hk⟩ := Toolkit.integerFrequency (b*d) hg
  obtain ⟨hs,hd⟩ := Toolkit.trigAt (d*a) (d*b) _ k (by simpa [mul_comm d b] using hk) hy
  have hM := (hasDerivAt_zpow j t (Or.inl ht)).const_mul c
  have algebra (z : ℂ) : z * (d*b/(c*t^j)) * (c*((j:ℂ)*t^(j-1))) = z*(d*(b*((j:ℂ)/t))) := by
    rw [zpow_sub_one₀ ht]
    field_simp [hc,ht,zpow_ne_zero j ht]
  simp only [mul_add,mul_assoc] at *
  constructor
  · exact (hs.comp t hM).congr_deriv (by simpa only [mul_assoc] using algebra (Complex.cos _))
  · exact (hd.comp t hM).congr_deriv (by simpa only [mul_assoc] using algebra (-Complex.sin _))

end

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem nextPower (A : ℂ) (k : ℤ) (h : A ≠ 0 ∨ 0 ≤ k) : A^(k+1) = A^k * A := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast, pow_succ]

theorem scaledSlope (c t : ℂ) (j : ℤ) (h : c*t^j ≠ 0) : t*((j:ℂ)/t)=j := by
  by_cases ht : t = 0
  · subst t
    by_cases hj : j = 0
    · simp [hj]
    · simp [zero_zpow j hj] at h
  · field_simp

def rule13_powerSinLogNondegeneratePeriodicLogPhase : CRule := { rule13_powerSinLogNondegenerate with
  id := rule13_powerSinLogNondegenerate.id ++ "_periodic_log_phase"
  conditions := rule13_powerSinLogNondegenerate.conditions ++ [noMonodromy] }

theorem rule13_powerSinLogNondegeneratePeriodicLogPhase_complex : rule13_powerSinLogNondegeneratePeriodicLogPhase.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rule13_powerSinLogNondegeneratePeriodicLogPhase.conditions rule13_powerSinLogNondegenerate.body rule13_powerSinLogNondegenerate.result
  intro env guards t hF
  have hc : ∀ g ∈ rule13_powerSinLogNondegenerate.conditions, g.Holds Interp.complex env := fun g hg => guards g (by simp [rule13_powerSinLogNondegeneratePeriodicLogPhase, hg])
  have hg := guards noMonodromy (by simp [rule13_powerSinLogNondegeneratePeriodicLogPhase])
  simp [noMonodromy,Cond.Holds,Defined,eval,Interp.complex] at hg
  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rule13_powerSinLogNondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.complex, h2] at hN0
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule13_powerSinLogNondegenerate, Defined, eval, Interp.complex, hm1, hk_m] at h
  have h_m : env "m" = (k : ℂ) := (intValue?_eq _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule13_powerSinLogNondegenerate, Defined, eval, Interp.complex, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (j : ℂ) := (intValue?_eq _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rule13_powerSinLogNondegenerate, Defined, eval, Interp.complex, hk_m, hk_n, hm1] at hw
    simp [rule13_powerSinLogNondegenerate, Defined, eval, Interp.complex, hk_n, e1, h2, hm1, hN0]
    grind
  · have hw := hF.self_of_nhds
    simp [rule13_powerSinLogNondegenerate, Defined, eval, Interp.complex, hk_m, hk_n, hm1] at hw
    have hpos : env "c" * t ^ j ≠ 0 := by
      rw [mul_ne_zero_iff]; tauto
    have hY0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left
        have h' := hw.1 h
        exact mul_ne_zero h'.1 h'.2
      · right; omega
    have hY1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hY0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hZ := scaledSlope _ t j hpos
    set W := (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2)))⁻¹ with hW_def
    have hU : (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2))) * W = 1 := by rw [hW_def]; exact mul_inv_cancel₀ (by simpa using hN0)
    have hfun : (fun w => eval Interp.complex (Function.update env "x" w) rule13_powerSinLogNondegenerate.result) =
        fun w => (((((env "m" + 1) * (env "e" * w) ^ (k + 1)) * Complex.sin (env "d" * (env "a" + (env "b" * Complex.log (env "c" * w ^ j))))) * W) + (((((((-1) * env "b") * env "d") * env "n") * (env "e" * w) ^ (k + 1)) * Complex.cos (env "d" * (env "a" + (env "b" * Complex.log (env "c" * w ^ j))))) * W)) := by
      funext w
      simp [rule13_powerSinLogNondegenerate, eval, Interp.complex, hk_n, e1, h2, hm1, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    rw [hfun]
    have hY := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hY1) ((hasDerivAt_id' t).const_mul (env "e"))
    have guard : j=0 ∨ Complex.exp (2*(Real.pi:ℂ)*(env "b"*env "d"))=1 := by
      rcases hg with h | h
      · exact Or.inl (by exact_mod_cast (h.symm.trans h_n).symm)
      · exact Or.inr h
    obtain ⟨hMd,hNd⟩ := trigMonomial (env "a") (env "b") (env "c") (env "d") t j hpos guard
    refine ((((hY.const_mul _).mul hMd).mul_const _).add (((hY.const_mul _).mul hNd).mul_const _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEF : eval Interp.complex (Function.update env "x" t) rule13_powerSinLogNondegenerate.body = (env "e" * t) ^ k * Complex.sin (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) := by
      simp [rule13_powerSinLogNondegenerate, eval, Interp.complex, hk_m, hk_n]
    rw [hEF, nextPower _ _ hY0]
    generalize Complex.sin (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) = S
    generalize Complex.cos (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) = C
    generalize (j : ℂ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (Em * W * env "b" * env "d" * env "e" * (C * (k : ℂ) + C + S * env "b" * env "d" * (j : ℂ))) * hZ + (Em * S) * hU

def rule14_powerCosLogNondegeneratePeriodicLogPhase : CRule := { rule14_powerCosLogNondegenerate with
  id := rule14_powerCosLogNondegenerate.id ++ "_periodic_log_phase"
  conditions := rule14_powerCosLogNondegenerate.conditions ++ [noMonodromy] }

theorem rule14_powerCosLogNondegeneratePeriodicLogPhase_complex : rule14_powerCosLogNondegeneratePeriodicLogPhase.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rule14_powerCosLogNondegeneratePeriodicLogPhase.conditions rule14_powerCosLogNondegenerate.body rule14_powerCosLogNondegenerate.result
  intro env guards t hF
  have hc : ∀ g ∈ rule14_powerCosLogNondegenerate.conditions, g.Holds Interp.complex env := fun g hg => guards g (by simp [rule14_powerCosLogNondegeneratePeriodicLogPhase, hg])
  have hg := guards noMonodromy (by simp [rule14_powerCosLogNondegeneratePeriodicLogPhase])
  simp [noMonodromy,Cond.Holds,Defined,eval,Interp.complex] at hg
  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rule14_powerCosLogNondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.complex, h2] at hN0
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule14_powerCosLogNondegenerate, Defined, eval, Interp.complex, hm1, hk_m] at h
  have h_m : env "m" = (k : ℂ) := (intValue?_eq _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule14_powerCosLogNondegenerate, Defined, eval, Interp.complex, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (j : ℂ) := (intValue?_eq _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rule14_powerCosLogNondegenerate, Defined, eval, Interp.complex, hk_m, hk_n, hm1] at hw
    simp [rule14_powerCosLogNondegenerate, Defined, eval, Interp.complex, hk_n, e1, h2, hm1, hN0]
    grind
  · have hw := hF.self_of_nhds
    simp [rule14_powerCosLogNondegenerate, Defined, eval, Interp.complex, hk_m, hk_n, hm1] at hw
    have hpos : env "c" * t ^ j ≠ 0 := by
      rw [mul_ne_zero_iff]; tauto
    have hY0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left
        have h' := hw.1 h
        exact mul_ne_zero h'.1 h'.2
      · right; omega
    have hY1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hY0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hZ := scaledSlope _ t j hpos
    set W := (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2)))⁻¹ with hW_def
    have hU : (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2))) * W = 1 := by rw [hW_def]; exact mul_inv_cancel₀ (by simpa using hN0)
    have hfun : (fun w => eval Interp.complex (Function.update env "x" w) rule14_powerCosLogNondegenerate.result) =
        fun w => (((((env "m" + 1) * (env "e" * w) ^ (k + 1)) * Complex.cos (env "d" * (env "a" + (env "b" * Complex.log (env "c" * w ^ j))))) * W) + (((((env "b" * env "d") * env "n") * (env "e" * w) ^ (k + 1)) * Complex.sin (env "d" * (env "a" + (env "b" * Complex.log (env "c" * w ^ j))))) * W)) := by
      funext w
      simp [rule14_powerCosLogNondegenerate, eval, Interp.complex, hk_n, e1, h2, hm1, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    rw [hfun]
    have hY := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hY1) ((hasDerivAt_id' t).const_mul (env "e"))
    have guard : j=0 ∨ Complex.exp (2*(Real.pi:ℂ)*(env "b"*env "d"))=1 := by
      rcases hg with h | h
      · exact Or.inl (by exact_mod_cast (h.symm.trans h_n).symm)
      · exact Or.inr h
    obtain ⟨hNd,hMd⟩ := trigMonomial (env "a") (env "b") (env "c") (env "d") t j hpos guard
    refine ((((hY.const_mul _).mul hMd).mul_const _).add (((hY.const_mul _).mul hNd).mul_const _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEF : eval Interp.complex (Function.update env "x" t) rule14_powerCosLogNondegenerate.body = (env "e" * t) ^ k * Complex.cos (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) := by
      simp [rule14_powerCosLogNondegenerate, eval, Interp.complex, hk_m, hk_n]
    rw [hEF, nextPower _ _ hY0]
    generalize Complex.sin (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) = S
    generalize Complex.cos (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) = C
    generalize (j : ℂ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (Em * W * env "b" * env "d" * env "e" * (C * env "b" * env "d" * (j : ℂ) - S * (k : ℂ) - S)) * hZ + (C * Em) * hU

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationRec172 OSR.IntegrationFindings Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem bx : ("b" : String) ≠ "x" := by decide

theorem dx : ("d" : String) ≠ "x" := by decide

/-- **Counterexample** to `∫ (e x)^m sin(d (a + b log(c x^n)))`: at `c = 1`
and the other metavariables `0`, the condition holds and the integrand is
defined everywhere, but the denominator `b^2 d^2 e n^2 + e (m+1)^2` is `0`. -/
theorem powSinLog_not (I : Interp 𝕜) (h1 : I.lnDefined 1) :
    ¬ AntiderivHoldsUnder I "x" rule13_powerSinLog.conditions rule13_powerSinLog.body rule13_powerSinLog.result := by
  refine not_antiderivHoldsUnder (fun s => if s = "c" then 1 else 0) 1 ?_
    (Eventually.of_forall fun _ => ?_) ?_
  · simp [rule13_powerSinLog, Cond.Holds, Defined, eval, Toolkit.integration_toInt?_two]
  · simp [rule13_powerSinLog, Defined, eval, Toolkit.integration_toInt?_zero, h1]
  · intro h
    simp only [rule13_powerSinLog, Defined, eval, Interp.toInt?_cast] at h
    simp [Toolkit.integration_toInt?_zero, Toolkit.integration_toInt?_one] at h

/-- counterexample: at c = 1 and the other metavariables 0 the condition b^2 d^2 n^2 + (m + 1)^2 ≠ 0 holds and the integrand is defined everywhere, but the denominator b^2 d^2 e n^2 + e (m + 1)^2 is 0 (Lean theorems powSinLog_counterexample_real and powSinLog_counterexample_complex). The rule needs e ≠ 0, which this migration does not add. -/
theorem rule13_powerSinLog_counterexample_real : ¬ rule13_powerSinLog.Holds .real :=
  powSinLog_not Interp.real (show (0 : ℝ) < 1 from one_pos)

/-- counterexample: at c = 1 and the other metavariables 0 the condition b^2 d^2 n^2 + (m + 1)^2 ≠ 0 holds and the integrand is defined everywhere, but the denominator b^2 d^2 e n^2 + e (m + 1)^2 is 0 (Lean theorems powSinLog_counterexample_real and powSinLog_counterexample_complex). The rule needs e ≠ 0, which this migration does not add. -/
theorem rule13_powerSinLog_counterexample_complex : ¬ rule13_powerSinLog.Holds .complex :=
  powSinLog_not Interp.complex (show (1 : ℂ) ≠ 0 from one_ne_zero)

/-- **Counterexample** to `∫ (e x)^m cos(d (a + b log(c x^n)))`, as for
`powSinLog`. -/
theorem powCosLog_not (I : Interp 𝕜) (h1 : I.lnDefined 1) :
    ¬ AntiderivHoldsUnder I "x" rule14_powerCosLog.conditions rule14_powerCosLog.body rule14_powerCosLog.result := by
  refine not_antiderivHoldsUnder (fun s => if s = "c" then 1 else 0) 1 ?_
    (Eventually.of_forall fun _ => ?_) ?_
  · simp [rule14_powerCosLog, Cond.Holds, Defined, eval, Toolkit.integration_toInt?_two]
  · simp [rule14_powerCosLog, Defined, eval, Toolkit.integration_toInt?_zero, h1]
  · intro h
    simp only [rule14_powerCosLog, Defined, eval, Interp.toInt?_cast] at h
    simp [Toolkit.integration_toInt?_zero, Toolkit.integration_toInt?_one] at h

/-- counterexample: at c = 1 and the other metavariables 0 the condition b^2 d^2 n^2 + (m + 1)^2 ≠ 0 holds and the integrand is defined everywhere, but the denominator b^2 d^2 e n^2 + e (m + 1)^2 is 0 (Lean theorems powCosLog_counterexample_real and powCosLog_counterexample_complex). The rule needs e ≠ 0, which this migration does not add. -/
theorem rule14_powerCosLog_counterexample_real : ¬ rule14_powerCosLog.Holds .real :=
  powCosLog_not Interp.real (show (0 : ℝ) < 1 from one_pos)

/-- counterexample: at c = 1 and the other metavariables 0 the condition b^2 d^2 n^2 + (m + 1)^2 ≠ 0 holds and the integrand is defined everywhere, but the denominator b^2 d^2 e n^2 + e (m + 1)^2 is 0 (Lean theorems powCosLog_counterexample_real and powCosLog_counterexample_complex). The rule needs e ≠ 0, which this migration does not add. -/
theorem rule14_powerCosLog_counterexample_complex : ¬ rule14_powerCosLog.Holds .complex :=
  powCosLog_not Interp.complex (show (1 : ℂ) ≠ 0 from one_ne_zero)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationRec172 OSR.IntegrationFindings Filter Topology

theorem two_real : intValue? (2 : ℝ) = some 2 := by
  simpa using intValue?_intCast (α := ℝ) 2

theorem negOne_real : intValue? (-1 : ℝ) = some (-1) := by
  simpa using intValue?_intCast (α := ℝ) (-1)

theorem rule1_real : rule1.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule1.conditions rule1.body rule1.result
  intro env _ t hF
  rcases hk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1, Defined, eval, Interp.real, Toolkit.nx, hk] at h
  have hn : env "n" = k := (intValue?_eq _ _).1 hk
  have hK : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1 ≠ 0 := by positivity
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule1.body ↔
      (k < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ k := by
    intro w
    simp [rule1, Defined, eval, Interp.real, Toolkit.cx, Toolkit.nx, hk]
  have hDG : ∀ w, Defined Interp.real (Function.update env "x" w) rule1.body →
      Defined Interp.real (Function.update env "x" w) rule1.result := by
    intro w hw
    have h := (hD w).1 hw
    simp [rule1, Defined, eval, Interp.real, bx, Toolkit.cx, dx, Toolkit.nx, hk, two_real, negOne_real,
      hK]
    exact h
  have hE : ∀ w, eval Interp.real (Function.update env "x" w) rule1.result =
      w * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ k))) *
          (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹ +
        -1 * env "b" * env "d" * env "n" * w *
          Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ k))) *
          (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹ := by
    intro w
    simp [rule1, eval, Interp.real, S1_1_1_1.ax, bx, Toolkit.cx, dx, Toolkit.nx, hk, two_real, negOne_real]
  have hEF : eval Interp.real (Function.update env "x" t) rule1.body =
      Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ k))) := by
    simp [rule1, eval, Interp.real, S1_1_1_1.ax, bx, Toolkit.cx, dx, Toolkit.nx, hk]
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w hw
  · obtain ⟨hk0, hpos⟩ := (hD t).1 hF.self_of_nhds
    have hne : t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    rw [hEF, funext hE]
    have hlog := ((hasDerivAt_zpow k t hne).const_mul (env "c")).log hpos.ne'
    have hU := ((hlog.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have h1 := ((hasDerivAt_id' t).mul hU.sin).mul_const
      (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹
    have h2 := (((hasDerivAt_id' t).const_mul (-1 * env "b" * env "d" * env "n")).mul
      hU.cos).mul_const (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹
    refine (h1.add h2).congr_deriv ?_
    rw [hn] at hK ⊢
    rcases eq_or_ne k 0 with rfl | hk1
    · simp
    · have ht : t ≠ 0 := by
        rcases hne with h | h
        · exact h
        · intro h0
          subst h0
          rw [zero_zpow k hk1, mul_zero] at hpos
          exact lt_irrefl 0 hpos
      have hc : env "c" ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hpos
        exact lt_irrefl 0 hpos
      have hz : t ^ k ≠ 0 := zpow_ne_zero k ht
      rw [zpow_sub_one₀ ht]
      field_simp
      ring

theorem rule2_real : rule2.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule2.conditions rule2.body rule2.result
  intro env _ t hF
  rcases hk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2, Defined, eval, Interp.real, Toolkit.nx, hk] at h
  have hn : env "n" = k := (intValue?_eq _ _).1 hk
  have hK : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1 ≠ 0 := by positivity
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule2.body ↔
      (k < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ k := by
    intro w
    simp [rule2, Defined, eval, Interp.real, Toolkit.cx, Toolkit.nx, hk]
  have hDG : ∀ w, Defined Interp.real (Function.update env "x" w) rule2.body →
      Defined Interp.real (Function.update env "x" w) rule2.result := by
    intro w hw
    have h := (hD w).1 hw
    simp [rule2, Defined, eval, Interp.real, bx, Toolkit.cx, dx, Toolkit.nx, hk, two_real, negOne_real,
      hK]
    exact h
  have hE : ∀ w, eval Interp.real (Function.update env "x" w) rule2.result =
      w * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ k))) *
          (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹ +
        env "b" * env "d" * env "n" * w *
          Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ k))) *
          (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹ := by
    intro w
    simp [rule2, eval, Interp.real, S1_1_1_1.ax, bx, Toolkit.cx, dx, Toolkit.nx, hk, two_real, negOne_real]
  have hEF : eval Interp.real (Function.update env "x" t) rule2.body =
      Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ k))) := by
    simp [rule2, eval, Interp.real, S1_1_1_1.ax, bx, Toolkit.cx, dx, Toolkit.nx, hk]
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w hw
  · obtain ⟨hk0, hpos⟩ := (hD t).1 hF.self_of_nhds
    have hne : t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    rw [hEF, funext hE]
    have hlog := ((hasDerivAt_zpow k t hne).const_mul (env "c")).log hpos.ne'
    have hU := ((hlog.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have h1 := ((hasDerivAt_id' t).mul hU.cos).mul_const
      (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹
    have h2 := (((hasDerivAt_id' t).const_mul (env "b" * env "d" * env "n")).mul
      hU.sin).mul_const (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹
    refine (h1.add h2).congr_deriv ?_
    rw [hn] at hK ⊢
    rcases eq_or_ne k 0 with rfl | hk1
    · simp
    · have ht : t ≠ 0 := by
        rcases hne with h | h
        · exact h
        · intro h0
          subst h0
          rw [zero_zpow k hk1, mul_zero] at hpos
          exact lt_irrefl 0 hpos
      have hc : env "c" ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hpos
        exact lt_irrefl 0 hpos
      have hz : t ^ k ≠ 0 := zpow_ne_zero k ht
      rw [zpow_sub_one₀ ht]
      field_simp
      ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationRec172 OSR.IntegrationFindings Filter Topology
variable {α : Type} [Field α] [CharZero α]

theorem ivc2 : intValue? (2 : α) = some 2 := by simpa using intValue?_intCast (α := α) 2

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationRec172 OSR.IntegrationFindings Filter Topology

theorem integration_csin_pi_I : Complex.sin (Real.pi * Complex.I) ≠ 0 := by
  rw [Complex.sin_mul_I, ← Complex.ofReal_sinh]
  exact mul_ne_zero (by exact_mod_cast (Real.sinh_pos_iff.2 Real.pi_pos).ne') Complex.I_ne_zero

/-- **Counterexample** over ℂ to `∫ sin(d (a + b log(c xⁿ)))`, at `a = 0`,
`b = c = d = n = 1` and `x = -1`. -/
theorem rule1_counterexample_complex : ¬ rule1.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule1.conditions rule1.body rule1.result
  intro h
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), Defined Interp.complex
      (Function.update (fun s => if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0) "x" v)
      rule1.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rule1, Defined, eval, Interp.complex, Toolkit.ivc1, hv]
  have hc := (h _ (by simp [rule1, Cond.Holds, Defined, eval, Interp.complex, ivc2]) (-1) hF).2.continuousAt
  apply Toolkit.not_continuous_clog (fun w l => w * Complex.sin l * 2⁻¹ - w * Complex.cos l * 2⁻¹)
    (by fun_prop) (by
      intro h
      apply integration_csin_pi_I
      simp [Complex.sin_neg, Complex.cos_neg] at h
      linear_combination -h)
  convert hc using 1
  funext w
  simp [rule1, eval, Interp.complex, Toolkit.ivc1, ivc2, Toolkit.ivcm1]
  ring

/-- **Counterexample** over ℂ to `∫ cos(d (a + b log(c xⁿ)))`, at the same
point. -/
theorem rule2_counterexample_complex : ¬ rule2.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule2.conditions rule2.body rule2.result
  intro h
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), Defined Interp.complex
      (Function.update (fun s => if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0) "x" v)
      rule2.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rule2, Defined, eval, Interp.complex, Toolkit.ivc1, hv]
  have hc := (h _ (by simp [rule2, Cond.Holds, Defined, eval, Interp.complex, ivc2]) (-1) hF).2.continuousAt
  apply Toolkit.not_continuous_clog (fun w l => w * Complex.cos l * 2⁻¹ + w * Complex.sin l * 2⁻¹)
    (by fun_prop) (by
      intro h
      apply integration_csin_pi_I
      simp [Complex.sin_neg, Complex.cos_neg] at h
      linear_combination -h)
  convert hc using 1
  funext w
  simp [rule2, eval, Interp.complex, Toolkit.ivc1, ivc2, Toolkit.ivcm1]
  ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule14_powerCosLogNondegenerate_real : rule14_powerCosLogNondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule14_powerCosLogNondegenerate.conditions rule14_powerCosLogNondegenerate.body rule14_powerCosLogNondegenerate.result
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rule14_powerCosLogNondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, h2] at hN0
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule14_powerCosLogNondegenerate, Defined, eval, Interp.real, hm1, hk_m] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule14_powerCosLogNondegenerate, Defined, eval, Interp.real, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (j : ℝ) := (intValue?_eq _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rule14_powerCosLogNondegenerate, Defined, eval, Interp.real, hk_m, hk_n, hm1] at hw
    simp [rule14_powerCosLogNondegenerate, Defined, eval, Interp.real, hk_n, e1, h2, hm1, hN0]
    exact ⟨fun h => hw.1 (by omega), hw.2.1, hw.2.2⟩
  · have hw := hF.self_of_nhds
    simp [rule14_powerCosLogNondegenerate, Defined, eval, Interp.real, hk_m, hk_n, hm1] at hw
    have hpos : 0 < env "c" * t ^ j := by first | exact hw.2.2 | exact hw.2 | tauto
    have hY0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left
        have h' := hw.1 h
        first | exact h' | exact mul_ne_zero h'.1 h'.2 | tauto
      · right; omega
    have hY1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hY0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hL := Toolkit.hasDerivAt_log_monomial _ t j hpos
    have hZ := Toolkit.mul_div_of_log_monomial _ t j hpos
    set W := (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2)))⁻¹ with hW_def
    have hU : (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2))) * W = 1 := by rw [hW_def]; exact mul_inv_cancel₀ (by simpa using hN0)
    have hfun : (fun w => eval Interp.real (Function.update env "x" w) rule14_powerCosLogNondegenerate.result) =
        fun w => (((((env "m" + 1) * (env "e" * w) ^ (k + 1)) * Real.cos (env "d" * (env "a" + (env "b" * Real.log (env "c" * w ^ j))))) * W) + (((((env "b" * env "d") * env "n") * (env "e" * w) ^ (k + 1)) * Real.sin (env "d" * (env "a" + (env "b" * Real.log (env "c" * w ^ j))))) * W)) := by
      funext w
      simp [rule14_powerCosLogNondegenerate, eval, Interp.real, hk_n, e1, h2, hm1, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    have hY := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hY1) ((hasDerivAt_id' t).const_mul (env "e"))
    have hT : HasDerivAt (fun w => (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j)))) (env "d" * (env "b" * ((j : ℝ) / t))) t :=
      ((hL.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have hMd := (Real.hasDerivAt_cos _).comp t hT
    have hNd := (Real.hasDerivAt_sin _).comp t hT
    refine ((((hY.const_mul _).mul hMd).mul_const _).add (((hY.const_mul _).mul hNd).mul_const _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEF : eval Interp.real (Function.update env "x" t) rule14_powerCosLogNondegenerate.body = (env "e" * t) ^ k * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      simp [rule14_powerCosLogNondegenerate, eval, Interp.real, hk_m, hk_n]
    rw [hEF, Toolkit.integrationRec95_zpow_succ_of _ _ hY0]
    have hpt := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j)))
    generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = S at hpt ⊢
    generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = C at hpt ⊢
    generalize (j : ℝ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (Em * W * env "b" * env "d" * env "e" * (C * env "b" * env "d" * (j : ℝ) - S * (k : ℝ) - S)) * hZ + (C * Em) * hU

end

section
open OSR OSR.Calculus

/-- integration.power_cos_log_nondegenerate_periodic_log_phase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rule14_powerCosLogNondegeneratePeriodicLogPhase_real : rule14_powerCosLogNondegeneratePeriodicLogPhase.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule14_powerCosLogNondegeneratePeriodicLogPhase.conditions rule14_powerCosLogNondegeneratePeriodicLogPhase.body rule14_powerCosLogNondegeneratePeriodicLogPhase.result
  intro env hc t hF
  exact (show AntiderivHoldsUnder Interp.real "x" rule14_powerCosLogNondegenerate.conditions rule14_powerCosLogNondegenerate.body rule14_powerCosLogNondegenerate.result from rule14_powerCosLogNondegenerate_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule13_powerSinLogNondegenerate_real : rule13_powerSinLogNondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule13_powerSinLogNondegenerate.conditions rule13_powerSinLogNondegenerate.body rule13_powerSinLogNondegenerate.result
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rule13_powerSinLogNondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, h2] at hN0
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule13_powerSinLogNondegenerate, Defined, eval, Interp.real, hm1, hk_m] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule13_powerSinLogNondegenerate, Defined, eval, Interp.real, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (j : ℝ) := (intValue?_eq _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rule13_powerSinLogNondegenerate, Defined, eval, Interp.real, hk_m, hk_n, hm1] at hw
    simp [rule13_powerSinLogNondegenerate, Defined, eval, Interp.real, hk_n, e1, h2, hm1, hN0]
    exact ⟨fun h => hw.1 (by omega), hw.2.1, hw.2.2⟩
  · have hw := hF.self_of_nhds
    simp [rule13_powerSinLogNondegenerate, Defined, eval, Interp.real, hk_m, hk_n, hm1] at hw
    have hpos : 0 < env "c" * t ^ j := by first | exact hw.2.2 | exact hw.2 | tauto
    have hY0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left
        have h' := hw.1 h
        first | exact h' | exact mul_ne_zero h'.1 h'.2 | tauto
      · right; omega
    have hY1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hY0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hL := Toolkit.hasDerivAt_log_monomial _ t j hpos
    have hZ := Toolkit.mul_div_of_log_monomial _ t j hpos
    set W := (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2)))⁻¹ with hW_def
    have hU : (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2))) * W = 1 := by rw [hW_def]; exact mul_inv_cancel₀ (by simpa using hN0)
    have hfun : (fun w => eval Interp.real (Function.update env "x" w) rule13_powerSinLogNondegenerate.result) =
        fun w => (((((env "m" + 1) * (env "e" * w) ^ (k + 1)) * Real.sin (env "d" * (env "a" + (env "b" * Real.log (env "c" * w ^ j))))) * W) + (((((((-1) * env "b") * env "d") * env "n") * (env "e" * w) ^ (k + 1)) * Real.cos (env "d" * (env "a" + (env "b" * Real.log (env "c" * w ^ j))))) * W)) := by
      funext w
      simp [rule13_powerSinLogNondegenerate, eval, Interp.real, hk_n, e1, h2, hm1, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    have hY := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hY1) ((hasDerivAt_id' t).const_mul (env "e"))
    have hT : HasDerivAt (fun w => (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j)))) (env "d" * (env "b" * ((j : ℝ) / t))) t :=
      ((hL.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have hMd := (Real.hasDerivAt_sin _).comp t hT
    have hNd := (Real.hasDerivAt_cos _).comp t hT
    refine ((((hY.const_mul _).mul hMd).mul_const _).add (((hY.const_mul _).mul hNd).mul_const _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEF : eval Interp.real (Function.update env "x" t) rule13_powerSinLogNondegenerate.body = (env "e" * t) ^ k * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      simp [rule13_powerSinLogNondegenerate, eval, Interp.real, hk_m, hk_n]
    rw [hEF, Toolkit.integrationRec95_zpow_succ_of _ _ hY0]
    have hpt := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j)))
    generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = S at hpt ⊢
    generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = C at hpt ⊢
    generalize (j : ℝ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (Em * W * env "b" * env "d" * env "e" * (C * (k : ℝ) + C + S * env "b" * env "d" * (j : ℝ))) * hZ + (Em * S) * hU

end

section
open OSR OSR.Calculus

/-- integration.power_sin_log_nondegenerate_periodic_log_phase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rule13_powerSinLogNondegeneratePeriodicLogPhase_real : rule13_powerSinLogNondegeneratePeriodicLogPhase.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule13_powerSinLogNondegeneratePeriodicLogPhase.conditions rule13_powerSinLogNondegeneratePeriodicLogPhase.body rule13_powerSinLogNondegeneratePeriodicLogPhase.result
  intro env hc t hF
  exact (show AntiderivHoldsUnder Interp.real "x" rule13_powerSinLogNondegenerate.conditions rule13_powerSinLogNondegenerate.body rule13_powerSinLogNondegenerate.result from rule13_powerSinLogNondegenerate_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_4_7_8_r13 with NeQ[Add[Multiply[Power[b, 2], Power[d, 2], e, Power[n, 2], Power[p, 2]], Multiply[e, Power[Add[m, 1], 2]]], 0] (numerically checked) -/
def rule15_nondegenerate : CRule where
  id := "integration.rubi_4_7_8_r13_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9054
  description := "rubi_4_7_8_r13 with NeQ[Add[Multiply[Power[b, 2], Power[d, 2], e, Power[n, 2], Power[p, 2]], Multiply[e, Power[Add[m, 1], 2]]], 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:13" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#13"

/-- rubi_4_7_8_r14 with NeQ[Add[Multiply[Power[b, 2], Power[d, 2], e, Power[n, 2], Power[p, 2]], Multiply[e, Power[Add[m, 1], 2]]], 0] (numerically checked) -/
def rule16_nondegenerate : CRule where
  id := "integration.rubi_4_7_8_r14_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9072
  description := "rubi_4_7_8_r14 with NeQ[Add[Multiply[Power[b, 2], Power[d, 2], e, Power[n, 2], Power[p, 2]], Multiply[e, Power[Add[m, 1], 2]]], 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:14" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#14"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at c = 1, p = -3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the integrand of the first integral in the result is not defined where it is evaluated for x = 1 (Lean theorem rubi478r20_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule24_counterexample_real : ¬ rule24.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" rule24.conditions rule24.body rule24.result rule24.integrals rule24.substs
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivSubstHolds_integrand (fun s => if s = "c" then (1 : ℝ) else if s = "p" then (-3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule24, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule24, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rule24, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [rule24, Defined, eval, Interp.real, substAt, List.lookup, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

/-- counterexample: at c = 1/2, d = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the integrand of the first integral in the result is not defined where it is evaluated for x = 1 (Lean theorem rubi478r19_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule23_counterexample_real : ¬ rule23.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" rule23.conditions rule23.body rule23.result rule23.integrals rule23.substs
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivSubstHolds_integrand (fun s => if s = "c" then ((1 : ℝ) / 2) else if s = "d" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule23, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule23, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rule23, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [rule23, Defined, eval, Interp.real, substAt, List.lookup, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at c = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the integrand of the first integral in the result is not defined where it is evaluated for x = 1 (Lean theorem rubi478r10_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule12_counterexample_real : ¬ rule12.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" rule12.conditions rule12.body rule12.result rule12.integrals rule12.substs
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivSubstHolds_integrand (fun s => if s = "c" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule12, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule12, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rule12, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [rule12, Defined, eval, Interp.real, substAt, List.lookup, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at c = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the integrand of the first integral in the result is not defined where it is evaluated for x = 1 (Lean theorem rubi478r9_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule11_counterexample_real : ¬ rule11.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" rule11.conditions rule11.body rule11.result rule11.integrals rule11.substs
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivSubstHolds_integrand (fun s => if s = "c" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule11, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule11, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rule11, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [rule11, Defined, eval, Interp.real, substAt, List.lookup, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem integrationRec27_csin_pi_I : Complex.sin (Real.pi * Complex.I) ≠ 0 := by
  rw [Complex.sin_mul_I, ← Complex.ofReal_sinh]
  exact mul_ne_zero (by exact_mod_cast (Real.sinh_pos_iff.2 Real.pi_pos).ne') Complex.I_ne_zero

theorem ccos_pi_I : Complex.cos (Real.pi * Complex.I) ≠ 0 := by
  rw [Complex.cos_mul_I, ← Complex.ofReal_cosh]
  exact_mod_cast (Real.cosh_pos Real.pi).ne'

/-- complex: counterexample at the branch cut of the principal logarithm: at p = 2, b = c = d = n = 1, a = 0 the integrand sin²(log x) is defined near x = -1, but the result jumps by 4 cos(π i) sin(π i)/5 ≠ 0 across the cut (Lean theorem sinPowLog_counterexample_complex). -/
theorem rule3_counterexample_complex : ¬ rule3.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule3.conditions rule3.body rule3.result
    rule3.integrals
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : String → ℂ → ℂ, Φ = fun h w =>
      w * (((rule3.integrals.lookup h).map
        (eval Interp.complex (Function.update (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ) "x" (-1)))).getD 0) := ⟨_, rfl⟩
  refine Toolkit.not_antiderivRecHolds_discont (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ) (-1) ?_ ?_ Φ ?_ ?_
  · norm_num [rule3, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec27_iv0, Toolkit.integrationRec27_iv1, Toolkit.integrationRec27_iv2, Toolkit.integrationRec27_ivm1]
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rule3, Defined, eval, Interp.complex, Toolkit.integrationRec27_iv0, Toolkit.integrationRec27_iv1, Toolkit.integrationRec27_iv2, Toolkit.integrationRec27_ivm1, hv]
  · simp only [rule3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [hΦd, List.lookup]; exact hasDerivAt_mul_const _)
  · have hfun : (fun v => eval Interp.complex (recEnv (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ)
        (rule3.integrals.map (·.1)) Φ "x" v) rule3.result) = fun w => (fun w l => w * Complex.sin l ^ 2 * (2 ^ 2 + 1)⁻¹ - 2 * w * Complex.cos l * Complex.sin l * (2 ^ 2 + 1)⁻¹) w (Complex.log w) + (fun w => 2 * (2 + -1) * (2 ^ 2 + 1)⁻¹ * Φ "I1" w) w := by
      funext w
      simp [rule3, eval, recEnv, Interp.complex, Toolkit.integrationRec27_iv0, Toolkit.integrationRec27_iv1, Toolkit.integrationRec27_iv2, Toolkit.integrationRec27_ivm1, Toolkit.ivs]
      try ring
    rw [hfun]
    exact Toolkit.not_continuous_clog_add (fun w l => w * Complex.sin l ^ 2 * (2 ^ 2 + 1)⁻¹ - 2 * w * Complex.cos l * Complex.sin l * (2 ^ 2 + 1)⁻¹) (by fun_prop) (by intro h; apply mul_ne_zero ccos_pi_I integrationRec27_csin_pi_I; simp [Complex.sin_neg, Complex.cos_neg] at h; linear_combination (5 / 4 : ℂ) * h)
      (fun w => 2 * (2 + -1) * (2 ^ 2 + 1)⁻¹ * Φ "I1" w) (by simp only [hΦd]; fun_prop)

/-- complex: counterexample at the branch cut of the principal logarithm: at p = 2, b = c = d = n = 1, a = 0 the integrand cos²(log x) is defined near x = -1, but the result jumps by 4 cos(π i) sin(π i)/5 ≠ 0 across the cut (Lean theorem cosPowLog_counterexample_complex). -/
theorem rule4_counterexample_complex : ¬ rule4.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule4.conditions rule4.body rule4.result
    rule4.integrals
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : String → ℂ → ℂ, Φ = fun h w =>
      w * (((rule4.integrals.lookup h).map
        (eval Interp.complex (Function.update (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ) "x" (-1)))).getD 0) := ⟨_, rfl⟩
  refine Toolkit.not_antiderivRecHolds_discont (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ) (-1) ?_ ?_ Φ ?_ ?_
  · norm_num [rule4, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec27_iv0, Toolkit.integrationRec27_iv1, Toolkit.integrationRec27_iv2, Toolkit.integrationRec27_ivm1]
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rule4, Defined, eval, Interp.complex, Toolkit.integrationRec27_iv0, Toolkit.integrationRec27_iv1, Toolkit.integrationRec27_iv2, Toolkit.integrationRec27_ivm1, hv]
  · simp only [rule4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [hΦd, List.lookup]; exact hasDerivAt_mul_const _)
  · have hfun : (fun v => eval Interp.complex (recEnv (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ)
        (rule4.integrals.map (·.1)) Φ "x" v) rule4.result) = fun w => (fun w l => w * Complex.cos l ^ 2 * (2 ^ 2 + 1)⁻¹ + 2 * w * Complex.cos l * Complex.sin l * (2 ^ 2 + 1)⁻¹) w (Complex.log w) + (fun w => 2 * (2 + -1) * (2 ^ 2 + 1)⁻¹ * Φ "I1" w) w := by
      funext w
      simp [rule4, eval, recEnv, Interp.complex, Toolkit.integrationRec27_iv0, Toolkit.integrationRec27_iv1, Toolkit.integrationRec27_iv2, Toolkit.integrationRec27_ivm1, Toolkit.ivs]
      try ring
    rw [hfun]
    exact Toolkit.not_continuous_clog_add (fun w l => w * Complex.cos l ^ 2 * (2 ^ 2 + 1)⁻¹ + 2 * w * Complex.cos l * Complex.sin l * (2 ^ 2 + 1)⁻¹) (by fun_prop) (by intro h; apply mul_ne_zero ccos_pi_I integrationRec27_csin_pi_I; simp [Complex.sin_neg, Complex.cos_neg] at h; linear_combination (-5 / 4 : ℂ) * h)
      (fun w => 2 * (2 + -1) * (2 ^ 2 + 1)⁻¹ * Φ "I1" w) (by simp only [hΦd]; fun_prop)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at b = 2, c = 2, d = 2, m = 2, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi478r13_counterexample_real and rubi478r13_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule15_counterexample_real : ¬ rule15.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule15.conditions rule15.body rule15.result rule15.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "m" ∨ s = "p" then 2 else 0) (1 : ℝ) (by simp [rule15, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule15, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((rule15.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "m" ∨ s = "p" then 2 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule15, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule15, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

/-- counterexample: at b = 2, c = 2, d = 2, m = 2, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi478r13_counterexample_real and rubi478r13_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule15_counterexample_complex : ¬ rule15.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule15.conditions rule15.body rule15.result rule15.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "m" ∨ s = "p" then 2 else 0) (1 : ℂ) (by simp [rule15, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule15, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((rule15.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "m" ∨ s = "p" then 2 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule15, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule15, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

/-- counterexample: at b = 2, c = 2, d = 2, m = 2, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi478r14_counterexample_real and rubi478r14_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule16_counterexample_real : ¬ rule16.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule16.conditions rule16.body rule16.result rule16.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "m" ∨ s = "p" then 2 else 0) (1 : ℝ) (by simp [rule16, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule16, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((rule16.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "m" ∨ s = "p" then 2 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule16, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule16, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

/-- counterexample: at b = 2, c = 2, d = 2, m = 2, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi478r14_counterexample_real and rubi478r14_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule16_counterexample_complex : ¬ rule16.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule16.conditions rule16.body rule16.result rule16.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "m" ∨ s = "p" then 2 else 0) (1 : ℂ) (by simp [rule16, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule16, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((rule16.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "m" ∨ s = "p" then 2 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule16, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule16, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- `∫ sin(d (a + b log(c xⁿ)))^p` reduces to `p - 2`, for an integer `p ≥ 2`, over ℝ. -/
theorem rule3_real : rule3.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule3.conditions rule3.body
    rule3.result rule3.integrals
  intro env hc t hF
  have hgp := hc (.gt (.var "p") (.int 1)) (by simp [rule3])
  have hK := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2))
    (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1))
    (.int 0)) (by simp [rule3])
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  simp only [Cond.Holds, Defined, eval, Interp.real, true_and] at hgp
  simp [Cond.Holds, Defined, eval, Interp.real, h2] at hK
  rcases hkp : intValue? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rule3, Defined, eval, Interp.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule3, Defined, eval, Interp.real, hkn] at h
  have hp : 1 < p := by rw [Toolkit.iv_val hkp] at hgp; exact_mod_cast hgp
  have hp1 : intValue? (env "p" + -1) = some (p - 1) :=
    (intValue?_eq _ _).2 (by rw [Toolkit.iv_val hkp]; push_cast; ring)
  have hp2 : intValue? (env "p" + -2) = some (p - 2) :=
    (intValue?_eq _ _).2 (by rw [Toolkit.iv_val hkp]; push_cast; ring)
  have hpn : ¬ p < 0 := by omega
  have hp1n : ¬ p - 1 < 0 := by omega
  have hp2n : ¬ p - 2 < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule3.body →
      (n < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ n := by
    intro w h
    simp [rule3, Defined, eval, Interp.real, hkn, hkp, hpn] at h
    exact h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule3, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h1'⟩ := hD w hw
    simp [Defined, eval, Interp.real, hkn, hp2, hp2n]
    exact ⟨h1, h1'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h1'⟩ := hD w hw
    simp [rule3, Defined, eval, Interp.real, recEnv, hkn, hkp, hpn, hp1, hp1n, h2, hm1, hK]
    try exact ⟨h1, h1'⟩
  · simp only [rule3, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨-, hc0⟩ := hD t hF.self_of_nhds
    set U : ℝ → ℝ := fun w => env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ n)) with hUdef
    have hU : HasDerivAt U (env "d" * (env "b" * ((n : ℝ) / t))) t :=
      (((Toolkit.hasDerivAt_log_monomial _ t n hc0).const_mul _).const_add _).const_mul _
    have hS : HasDerivAt (fun w => Real.sin (U w)) (Real.cos (U t) * (env "d" * (env "b" * ((n : ℝ) / t)))) t :=
      (Real.hasDerivAt_sin _).comp t hU
    have hC : HasDerivAt (fun w => Real.cos (U w)) (-Real.sin (U t) * (env "d" * (env "b" * ((n : ℝ) / t)))) t :=
      (Real.hasDerivAt_cos _).comp t hU
    have hSp := (hasDerivAt_zpow p (Real.sin (U t)) (Or.inr (by omega))).comp t hS
    have hSp1 := (hasDerivAt_zpow (p - 1) (Real.sin (U t)) (Or.inr (by omega))).comp t hS
    set K := env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + 1 with hKdef
    have key := ((((hasDerivAt_id t).mul hSp).mul_const K⁻¹).add
      (((((hasDerivAt_id t).const_mul (-1 * env "b" * env "d" * env "n" * env "p")).mul hC).mul
        hSp1).mul_const K⁻¹)).add
      (hΦ.const_mul (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * K⁻¹))
    convert key using 1
    · funext w
      simp [rule3, eval, recEnv, Interp.real, hkn, hkp, hp1, h2, hm1, hUdef, hKdef]
    · simp [rule3, eval, Interp.real, hkn, hkp, hp2, h2, hm1, hUdef, hKdef]
      have e1 := Toolkit.mul_div_of_log_monomial _ t n hc0
      have hKne : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + 1 ≠ 0 := hK
      have hI := mul_inv_cancel₀ hKne
      rw [Toolkit.iv_val hkn, Toolkit.iv_val hkp] at hI ⊢
      generalize ((env "b" ^ 2 * env "d" ^ 2 * (n : ℝ) ^ 2 * (p : ℝ) ^ 2 + 1)⁻¹) = J at hI ⊢
      have hpy := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n)))
      generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n))) = S at hpy ⊢
      generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n))) = C at hpy ⊢
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = (j : ℤ) + 2 := ⟨(p - 2).toNat, by omega⟩
      rw [show ((j : ℤ) + 2) = ((j + 2 : ℕ) : ℤ) by push_cast; ring,
        show ((j + 2 : ℕ) : ℤ) - 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
        show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring,
        show ((j + 2 : ℕ) : ℤ) - 2 = (j : ℤ) by push_cast; ring] at *
      simp only [zpow_natCast] at *
      push_cast at *
      set X := env "d" * env "b"
      set q : ℝ := (j : ℝ) + 2
      linear_combination (-(S ^ (j + 2))) * hI +
        (-J * (q * X * S ^ (j + 1) * C + X ^ 2 * n * q * S ^ (j + 2) -
          X ^ 2 * n * q * (q - 1) * C ^ 2 * S ^ j)) * e1 +
        (J * X ^ 2 * n ^ 2 * q * (q - 1) * S ^ j) * hpy

/-- `∫ cos(d (a + b log(c xⁿ)))^p` reduces to `p - 2`, for an integer `p ≥ 2`, over ℝ. -/
theorem rule4_real : rule4.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule4.conditions rule4.body
    rule4.result rule4.integrals
  intro env hc t hF
  have hgp := hc (.gt (.var "p") (.int 1)) (by simp [rule4])
  have hK := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2))
    (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1))
    (.int 0)) (by simp [rule4])
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  simp only [Cond.Holds, Defined, eval, Interp.real, true_and] at hgp
  simp [Cond.Holds, Defined, eval, Interp.real, h2] at hK
  rcases hkp : intValue? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rule4, Defined, eval, Interp.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule4, Defined, eval, Interp.real, hkn] at h
  have hp : 1 < p := by rw [Toolkit.iv_val hkp] at hgp; exact_mod_cast hgp
  have hp1 : intValue? (env "p" + -1) = some (p - 1) :=
    (intValue?_eq _ _).2 (by rw [Toolkit.iv_val hkp]; push_cast; ring)
  have hp2 : intValue? (env "p" + -2) = some (p - 2) :=
    (intValue?_eq _ _).2 (by rw [Toolkit.iv_val hkp]; push_cast; ring)
  have hpn : ¬ p < 0 := by omega
  have hp1n : ¬ p - 1 < 0 := by omega
  have hp2n : ¬ p - 2 < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule4.body →
      (n < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ n := by
    intro w h
    simp [rule4, Defined, eval, Interp.real, hkn, hkp, hpn] at h
    exact h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule4, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h1'⟩ := hD w hw
    simp [Defined, eval, Interp.real, hkn, hp2, hp2n]
    exact ⟨h1, h1'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h1'⟩ := hD w hw
    simp [rule4, Defined, eval, Interp.real, recEnv, hkn, hkp, hpn, hp1, hp1n, h2, hm1, hK]
    try exact ⟨h1, h1'⟩
  · simp only [rule4, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨-, hc0⟩ := hD t hF.self_of_nhds
    set U : ℝ → ℝ := fun w => env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ n)) with hUdef
    have hU : HasDerivAt U (env "d" * (env "b" * ((n : ℝ) / t))) t :=
      (((Toolkit.hasDerivAt_log_monomial _ t n hc0).const_mul _).const_add _).const_mul _
    have hS : HasDerivAt (fun w => Real.sin (U w)) (Real.cos (U t) * (env "d" * (env "b" * ((n : ℝ) / t)))) t :=
      (Real.hasDerivAt_sin _).comp t hU
    have hC : HasDerivAt (fun w => Real.cos (U w)) (-Real.sin (U t) * (env "d" * (env "b" * ((n : ℝ) / t)))) t :=
      (Real.hasDerivAt_cos _).comp t hU
    have hSp := (hasDerivAt_zpow p (Real.cos (U t)) (Or.inr (by omega))).comp t hC
    have hSp1 := (hasDerivAt_zpow (p - 1) (Real.cos (U t)) (Or.inr (by omega))).comp t hC
    set K := env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + 1 with hKdef
    have key := ((((hasDerivAt_id t).mul hSp).mul_const K⁻¹).add
      (((((hasDerivAt_id t).const_mul (env "b" * env "d" * env "n" * env "p")).mul hSp1).mul
        hS).mul_const K⁻¹)).add
      (hΦ.const_mul (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * K⁻¹))
    convert key using 1
    · funext w
      simp [rule4, eval, recEnv, Interp.real, hkn, hkp, hp1, h2, hm1, hUdef, hKdef]
    · simp [rule4, eval, Interp.real, hkn, hkp, hp2, h2, hm1, hUdef, hKdef]
      have e1 := Toolkit.mul_div_of_log_monomial _ t n hc0
      have hKne : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + 1 ≠ 0 := hK
      have hI := mul_inv_cancel₀ hKne
      rw [Toolkit.iv_val hkn, Toolkit.iv_val hkp] at hI ⊢
      generalize ((env "b" ^ 2 * env "d" ^ 2 * (n : ℝ) ^ 2 * (p : ℝ) ^ 2 + 1)⁻¹) = J at hI ⊢
      have hpy := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n)))
      generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n))) = S at hpy ⊢
      generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n))) = C at hpy ⊢
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = (j : ℤ) + 2 := ⟨(p - 2).toNat, by omega⟩
      rw [show ((j : ℤ) + 2) = ((j + 2 : ℕ) : ℤ) by push_cast; ring,
        show ((j + 2 : ℕ) : ℤ) - 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
        show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring,
        show ((j + 2 : ℕ) : ℤ) - 2 = (j : ℤ) by push_cast; ring] at *
      simp only [zpow_natCast] at *
      push_cast at *
      set X := env "d" * env "b"
      set q : ℝ := (j : ℝ) + 2
      linear_combination (-(C ^ (j + 2))) * hI +
        (-J * (-(q * X * C ^ (j + 1) * S) + X ^ 2 * n * q * C ^ (j + 2) -
          X ^ 2 * n * q * (q - 1) * S ^ 2 * C ^ j)) * e1 +
        (J * X ^ 2 * n ^ 2 * q * (q - 1) * C ^ j) * hpy

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem integrationRec83_toInt?_neg_one (I : Interp 𝕜) : I.toInt? (-1 : 𝕜) = some (-1) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec83_zpow_succ_of (A : 𝕜) (k : ℤ) (h : A ≠ 0 ∨ 0 ≤ k) : A ^ (k + 1) = A ^ k * A := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_succ]

theorem integrationRec83_toInt?_two (I : Interp 𝕜) : I.toInt? (2 : 𝕜) = some 2 :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec83_toInt?_four (I : Interp 𝕜) : I.toInt? (4 : 𝕜) = some 4 :=
  (I.toInt?_eq _ _).2 (by simp)

/-- **4.7.8 #13** with `b² d² n² p² + (m + 1)² ≠ 0`, `e ≠ 0` and `p > 1`, over ℝ: the
reduction of `(e x)^m sin(d (a + b log (c xⁿ)))^p`. -/
theorem rule15_nondegenerate_real : rule15_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule15_nondegenerate.conditions rule15_nondegenerate.body
    rule15_nondegenerate.result rule15_nondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hW0 : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + (env "m" + 1) ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0)) (by simp [rule15_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, h2] using h
  have hW1 : env "b" ^ 2 * env "d" ^ 2 * env "e" * env "n" ^ 2 * env "p" ^ 2 + env "e" * (env "m" + 1) ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rule15_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, h2] using h
  have he0 : env "e" ≠ 0 := by
    intro h; apply hW1; rw [h]; ring
  have hg := hc (.gt (.var "p") (.int 1)) (by simp [rule15_nondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule15_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule15_nondegenerate, Defined, eval, Interp.real, hkm, hkn] at h
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule15_nondegenerate, Defined, eval, Interp.real, hkm, hkn, hkp] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq _ _).1 hkm
  have h_n : env "n" = (j : ℝ) := (intValue?_eq _ _).1 hkn
  have h_p : env "p" = (q : ℝ) := (intValue?_eq _ _).1 hkp
  have hq : 1 < q := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [h_p] at hg
    have h' : Interp.real.lt ((((1 : ℤ)) : ℚ) : ℝ) ((q : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (Interp.real_lt_rat _ _).1 h'
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hq2 : ¬ q - 2 < 0 := by omega
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1 * 1) = some (q - 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : intValue? (env "p" + -1) = some (q - 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2 : intValue? (env "p" + -1 * 2) = some (q - 2) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2' : intValue? (env "p" + -2) = some (q - 2) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule15_nondegenerate.body →
      (k < 0 → ¬env "e" * w = 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simp [rule15_nondegenerate, Defined, eval, Interp.real, hkm, hkn, hkp, hq0] at h
    first | exact ⟨h.1, h.2.2⟩ | exact ⟨h.1, h.2.1⟩ | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1, h.1.2.2⟩ | exact ⟨fun hk => mul_ne_zero (h.1 hk).1 (h.1 hk).2, h.2.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule15_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw' := hw
    simp [rule15_nondegenerate, Defined, eval, Interp.real, hkm, hkn, hkp, hq0] at hw'
    simp [Defined, eval, Interp.real, hkm, hkn, ep2, ep2', hq2]
    first | exact hw' | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hw' := hw
    simp [rule15_nondegenerate, Defined, eval, Interp.real, hkm, hkn, hkp, hq0] at hw'
    simp [rule15_nondegenerate, Defined, eval, Interp.real, recEnv, hkm, hkn, hkp, e1, ep1, ep1', h2, hm1, hq0, hq1]
    obtain ⟨hE, hpos⟩ := hD w hw
    refine ⟨⟨⟨fun h => ?_, fun h hw0 => ?_, hpos⟩, hW1⟩, hW0⟩
    · have h' := hE (by omega)
      exact ⟨fun h0 => h' (by rw [h0]; ring), fun h0 => h' (by rw [h0]; ring)⟩
    · rw [hw0, zero_zpow j (by omega), mul_zero] at hpos
      exact lt_irrefl 0 hpos
  · simp only [rule15_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hE, hpos⟩ := hD t hF.self_of_nhds
    have hEt : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hE h)
      · exact Or.inr (by omega)
    have hEt1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hEt with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * t) ^ k * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkm, hkn, ep2, ep2']
    have hEF : eval Interp.real (Function.update env "x" t) rule15_nondegenerate.body = (env "e" * t) ^ k * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ q := by
      simp [rule15_nondegenerate, eval, Interp.real, hkm, hkn, hkp]
    set W1 := (env "b" ^ 2 * env "d" ^ 2 * env "e" * env "n" ^ 2 * env "p" ^ 2 + env "e" * (env "m" + 1) ^ 2)⁻¹ with hW1_def
    set W0 := (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + (env "m" + 1) ^ 2)⁻¹ with hW0_def
    have hU1 : (env "b" ^ 2 * env "d" ^ 2 * env "e" * env "n" ^ 2 * env "p" ^ 2 + env "e" * (env "m" + 1) ^ 2) * W1 = 1 := by rw [hW1_def]; exact mul_inv_cancel₀ hW1
    have hU0 : (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + (env "m" + 1) ^ 2) * W0 = 1 := by rw [hW0_def]; exact mul_inv_cancel₀ hW0
    have hfun : (fun w => eval Interp.real (recEnv env (rule15_nondegenerate.integrals.map (·.1)) Φ "x" w) rule15_nondegenerate.result) =
        fun w => (env "m" + 1) * (env "e" * w) ^ (k + 1) * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j))) ^ q * W1 +
          (-1 * env "b" * env "d" * env "n" * env "p") * (env "e" * w) ^ (k + 1) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j))) * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j))) ^ (q - 1) * W1 +
          env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * W0 * Φ "I1" w := by
      funext w
      simp [rule15_nondegenerate, eval, Interp.real, recEnv, hkm, hkn, hkp, e1, ep1, ep1', h2, hm1, hW1_def, hW0_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlog : HasDerivAt (fun w => Real.log (env "c" * w ^ j)) ((j : ℝ) / t) t :=
      Toolkit.hasDerivAt_log_monomial _ t j hpos
    have hZ : t * ((j : ℝ) / t) = j := Toolkit.mul_div_of_log_monomial _ t j hpos
    have hu : HasDerivAt (fun w => (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j)))) (env "d" * (env "b" * ((j : ℝ) / t))) t :=
      ((hlog.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have hMd := (Real.hasDerivAt_sin _).comp t hu
    have hNd := (Real.hasDerivAt_cos _).comp t hu
    have hY : HasDerivAt (fun w => (env "e" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "e" * t) ^ (k + 1 - 1) * (env "e" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hEt1) ((hasDerivAt_id' t).const_mul (env "e"))
    have hMq := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hMd
    have hMq1 := HasDerivAt.comp t (hasDerivAt_zpow (q - 1) _ (Or.inr (by omega))) hMd
    refine (((((hY.const_mul (env "m" + 1)).mul hMq).mul_const W1).add ((((hY.const_mul (-1 * env "b" * env "d" * env "n" * env "p")).mul hNd).mul hMq1).mul_const W1)).add
      (hΦ'.const_mul (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * W0))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have hY1 : (env "e" * t) ^ (k + 1) = (env "e" * t) ^ k * (env "e" * t) := integrationRec83_zpow_succ_of _ _ hEt
    have hM0 : Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ q = Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2) * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      rw [← integrationRec83_zpow_succ_of _ _ (Or.inr (by omega)), ← integrationRec83_zpow_succ_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hM1 : Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 1) = Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2) * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      rw [← integrationRec83_zpow_succ_of _ _ (Or.inr (by omega))]; congr 1; ring
    rw [show q - 1 - 1 = q - 2 by ring, hY1, hM0, hM1]
    have hpt := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j)))
    generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2) = R
    generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = S at hpt ⊢
    generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = C at hpt ⊢
    generalize (j : ℝ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W1 W0
    simp only [h_m, h_n, h_p] at hU1 hU0 ⊢
    push_cast
    linear_combination (-Em*R*W1*env "b"*env "d"*env "e"*(q : ℝ)*(C^2*env "b"*env "d"*(j : ℝ)*(q : ℝ) - C^2*env "b"*env "d"*(j : ℝ) - C*S*(k : ℝ) - C*S - S^2*env "b"*env "d"*(j : ℝ))) * hZ + (-Em*R*W1*env "b"^2*env "d"^2*env "e"*(j : ℝ)^2*(q : ℝ)*((q : ℝ) - 1)) * hpt + (Em*R*(S^2 + W0*env "b"^2*env "d"^2*(j : ℝ)^2*(q : ℝ) + W0*(k : ℝ)^2 + 2*W0*(k : ℝ) + W0 - 1)) * hU1 + (-Em*R*(W1*env "b"^2*env "d"^2*env "e"*(j : ℝ)^2*(q : ℝ) + W1*env "e"*(k : ℝ)^2 + 2*W1*env "e"*(k : ℝ) + W1*env "e" - 1)) * hU0

/-- **4.7.8 #14** with `b² d² n² p² + (m + 1)² ≠ 0`, `e ≠ 0` and `p > 1`, over ℝ: the
reduction of `(e x)^m cos(d (a + b log (c xⁿ)))^p`. -/
theorem rule16_nondegenerate_real : rule16_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule16_nondegenerate.conditions rule16_nondegenerate.body
    rule16_nondegenerate.result rule16_nondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hW0 : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + (env "m" + 1) ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0)) (by simp [rule16_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, h2] using h
  have hW1 : env "b" ^ 2 * env "d" ^ 2 * env "e" * env "n" ^ 2 * env "p" ^ 2 + env "e" * (env "m" + 1) ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rule16_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, h2] using h
  have he0 : env "e" ≠ 0 := by
    intro h; apply hW1; rw [h]; ring
  have hg := hc (.gt (.var "p") (.int 1)) (by simp [rule16_nondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule16_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule16_nondegenerate, Defined, eval, Interp.real, hkm, hkn] at h
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule16_nondegenerate, Defined, eval, Interp.real, hkm, hkn, hkp] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq _ _).1 hkm
  have h_n : env "n" = (j : ℝ) := (intValue?_eq _ _).1 hkn
  have h_p : env "p" = (q : ℝ) := (intValue?_eq _ _).1 hkp
  have hq : 1 < q := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [h_p] at hg
    have h' : Interp.real.lt ((((1 : ℤ)) : ℚ) : ℝ) ((q : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (Interp.real_lt_rat _ _).1 h'
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hq2 : ¬ q - 2 < 0 := by omega
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1 * 1) = some (q - 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : intValue? (env "p" + -1) = some (q - 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2 : intValue? (env "p" + -1 * 2) = some (q - 2) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2' : intValue? (env "p" + -2) = some (q - 2) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule16_nondegenerate.body →
      (k < 0 → ¬env "e" * w = 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simp [rule16_nondegenerate, Defined, eval, Interp.real, hkm, hkn, hkp, hq0] at h
    first | exact ⟨h.1, h.2.2⟩ | exact ⟨h.1, h.2.1⟩ | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1, h.1.2.2⟩ | exact ⟨fun hk => mul_ne_zero (h.1 hk).1 (h.1 hk).2, h.2.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule16_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw' := hw
    simp [rule16_nondegenerate, Defined, eval, Interp.real, hkm, hkn, hkp, hq0] at hw'
    simp [Defined, eval, Interp.real, hkm, hkn, ep2, ep2', hq2]
    first | exact hw' | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hw' := hw
    simp [rule16_nondegenerate, Defined, eval, Interp.real, hkm, hkn, hkp, hq0] at hw'
    simp [rule16_nondegenerate, Defined, eval, Interp.real, recEnv, hkm, hkn, hkp, e1, ep1, ep1', h2, hm1, hq0, hq1]
    obtain ⟨hE, hpos⟩ := hD w hw
    refine ⟨⟨⟨fun h => ?_, fun h hw0 => ?_, hpos⟩, hW1⟩, hW0⟩
    · have h' := hE (by omega)
      exact ⟨fun h0 => h' (by rw [h0]; ring), fun h0 => h' (by rw [h0]; ring)⟩
    · rw [hw0, zero_zpow j (by omega), mul_zero] at hpos
      exact lt_irrefl 0 hpos
  · simp only [rule16_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hE, hpos⟩ := hD t hF.self_of_nhds
    have hEt : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hE h)
      · exact Or.inr (by omega)
    have hEt1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hEt with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * t) ^ k * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkm, hkn, ep2, ep2']
    have hEF : eval Interp.real (Function.update env "x" t) rule16_nondegenerate.body = (env "e" * t) ^ k * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ q := by
      simp [rule16_nondegenerate, eval, Interp.real, hkm, hkn, hkp]
    set W1 := (env "b" ^ 2 * env "d" ^ 2 * env "e" * env "n" ^ 2 * env "p" ^ 2 + env "e" * (env "m" + 1) ^ 2)⁻¹ with hW1_def
    set W0 := (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + (env "m" + 1) ^ 2)⁻¹ with hW0_def
    have hU1 : (env "b" ^ 2 * env "d" ^ 2 * env "e" * env "n" ^ 2 * env "p" ^ 2 + env "e" * (env "m" + 1) ^ 2) * W1 = 1 := by rw [hW1_def]; exact mul_inv_cancel₀ hW1
    have hU0 : (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + (env "m" + 1) ^ 2) * W0 = 1 := by rw [hW0_def]; exact mul_inv_cancel₀ hW0
    have hfun : (fun w => eval Interp.real (recEnv env (rule16_nondegenerate.integrals.map (·.1)) Φ "x" w) rule16_nondegenerate.result) =
        fun w => (env "m" + 1) * (env "e" * w) ^ (k + 1) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j))) ^ q * W1 +
          (env "b" * env "d" * env "n" * env "p") * (env "e" * w) ^ (k + 1) * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j))) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j))) ^ (q - 1) * W1 +
          env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * W0 * Φ "I1" w := by
      funext w
      simp [rule16_nondegenerate, eval, Interp.real, recEnv, hkm, hkn, hkp, e1, ep1, ep1', h2, hm1, hW1_def, hW0_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlog : HasDerivAt (fun w => Real.log (env "c" * w ^ j)) ((j : ℝ) / t) t :=
      Toolkit.hasDerivAt_log_monomial _ t j hpos
    have hZ : t * ((j : ℝ) / t) = j := Toolkit.mul_div_of_log_monomial _ t j hpos
    have hu : HasDerivAt (fun w => (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j)))) (env "d" * (env "b" * ((j : ℝ) / t))) t :=
      ((hlog.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have hMd := (Real.hasDerivAt_cos _).comp t hu
    have hNd := (Real.hasDerivAt_sin _).comp t hu
    have hY : HasDerivAt (fun w => (env "e" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "e" * t) ^ (k + 1 - 1) * (env "e" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hEt1) ((hasDerivAt_id' t).const_mul (env "e"))
    have hMq := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hMd
    have hMq1 := HasDerivAt.comp t (hasDerivAt_zpow (q - 1) _ (Or.inr (by omega))) hMd
    refine (((((hY.const_mul (env "m" + 1)).mul hMq).mul_const W1).add ((((hY.const_mul (env "b" * env "d" * env "n" * env "p")).mul hNd).mul hMq1).mul_const W1)).add
      (hΦ'.const_mul (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * W0))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have hY1 : (env "e" * t) ^ (k + 1) = (env "e" * t) ^ k * (env "e" * t) := integrationRec83_zpow_succ_of _ _ hEt
    have hM0 : Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ q = Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      rw [← integrationRec83_zpow_succ_of _ _ (Or.inr (by omega)), ← integrationRec83_zpow_succ_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hM1 : Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 1) = Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      rw [← integrationRec83_zpow_succ_of _ _ (Or.inr (by omega))]; congr 1; ring
    rw [show q - 1 - 1 = q - 2 by ring, hY1, hM0, hM1]
    have hpt := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j)))
    generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2) = R
    generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = S at hpt ⊢
    generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = C at hpt ⊢
    generalize (j : ℝ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W1 W0
    simp only [h_m, h_n, h_p] at hU1 hU0 ⊢
    push_cast
    linear_combination (Em*R*W1*env "b"*env "d"*env "e"*(q : ℝ)*(C^2*env "b"*env "d"*(j : ℝ) - C*S*(k : ℝ) - C*S - S^2*env "b"*env "d"*(j : ℝ)*(q : ℝ) + S^2*env "b"*env "d"*(j : ℝ))) * hZ + (-Em*R*W1*env "b"^2*env "d"^2*env "e"*(j : ℝ)^2*(q : ℝ)*((q : ℝ) - 1)) * hpt + (Em*R*(C^2 + W0*env "b"^2*env "d"^2*(j : ℝ)^2*(q : ℝ) + W0*(k : ℝ)^2 + 2*W0*(k : ℝ) + W0 - 1)) * hU1 + (-Em*R*(W1*env "b"^2*env "d"^2*env "e"*(j : ℝ)^2*(q : ℝ) + W1*env "e"*(k : ℝ)^2 + 2*W1*env "e"*(k : ℝ) + W1*env "e" - 1)) * hU0

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 4.7.8 #15 fails over `ℝ` at `b = 0`, `m = -1`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule17_fractional_counterexample_real : ¬rule17.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule17 h (by simp [rule17, List.lookup])
    (fun s => if s = "b" then 0 else if s = "m" then -1 else 1)
    (by real_defined [rule17])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule17, h0, h0.ne', pow_pos h0 2])
  real_defined [rule17] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.8 #13: lowering `p` by 2. -/
theorem rubi478r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule15_nondegenerate.conditions
      rule15_nondegenerate.body rule15_nondegenerate.result
      rule15_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule15_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (d * (a + b * I.ln (c * P.pow x n)))) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (d * (a + b * I.ln (c * P.pow x n)))) (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.sin (d * (a + b * I.ln (c * P.pow v n)))) hb4.self_of_nhds
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sin _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_add
    ((((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cos _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.sin (d * (a + b * I.ln (c * P.pow v n)))) hd3.self_of_nhds
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sin _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = P.pow
    (I.sin (d * (a + b * I.ln (c * P.pow t n)))) p / (I.sin (d * (a + b * I.ln (c * P.pow t n)))) ^
    1 := by
    rw [K.pow_shift hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.sin (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = P.pow
    (I.sin (d * (a + b * I.ln (c * P.pow t n)))) p / (I.sin (d * (a + b * I.ln (c * P.pow t n)))) ^
    2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (I.sin (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = W1 at *
  generalize P.pow (I.sin (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = W2 at *
  generalize P.pow (I.sin (d * (a + b * I.ln (c * P.pow t n)))) p = W3 at *
  have hsc3 := fc.sq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.sin (d * (a + b * I.ln (c * P.pow t n))) = sn1 at *
  generalize I.cos (d * (a + b * I.ln (c * P.pow t n))) = cs1 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + (m + 1) ^ 2 = w1 at *
  generalize hw2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + e * (m + 1) ^ 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule15_nondegenerate_fractional_real : rule15_nondegenerate.HoldsF .real :=
  rubi478r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real
    S4_7.real_ord

/-- 4.7.8 #14: lowering `p` by 2. -/
theorem rubi478r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule16_nondegenerate.conditions
      rule16_nondegenerate.body rule16_nondegenerate.result
      rule16_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule16_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (d * (a + b * I.ln (c * P.pow x n)))) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (d * (a + b * I.ln (c * P.pow x n)))) (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.cos (d * (a + b * I.ln (c * P.pow v n)))) hb4.self_of_nhds
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cos _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_add
    (((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sin _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.cos (d * (a + b * I.ln (c * P.pow v n)))) hd3.self_of_nhds
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cos _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = P.pow
    (I.cos (d * (a + b * I.ln (c * P.pow t n)))) p / (I.cos (d * (a + b * I.ln (c * P.pow t n)))) ^
    1 := by
    rw [K.pow_shift hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = P.pow
    (I.cos (d * (a + b * I.ln (c * P.pow t n)))) p / (I.cos (d * (a + b * I.ln (c * P.pow t n)))) ^
    2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = W1 at *
  generalize P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = W2 at *
  generalize P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) p = W3 at *
  have hsc3 := fc.sq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.sin (d * (a + b * I.ln (c * P.pow t n))) = sn1 at *
  generalize I.cos (d * (a + b * I.ln (c * P.pow t n))) = cs1 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + (m + 1) ^ 2 = w1 at *
  generalize hw2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + e * (m + 1) ^ 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule16_nondegenerate_fractional_real : rule16_nondegenerate.HoldsF .real :=
  rubi478r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real
    S4_7.real_ord

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- If a rule holds, its new integrands are defined at `1` when its integrand is defined near
`1`. -/
theorem rec_integral_defined {I : Interp ℝ} {P : PowerExt I} (r : CRule)
    (h : AntiderivRecHoldsF I P r.x r.conditions r.body r.result r.integrals) (env : String → ℝ)
    (hcs : ∀ c ∈ r.conditions, CondF I P env c)
    (hF : ∀ v, 1 / 2 < v → v < 2 →
      DefinedF I P (Function.update env r.x v) r.body) :
    ∀ i ∈ r.integrals, DefinedF I P (Function.update env r.x 1) i.2 :=
  fun i hi => ((h env hcs 1 (near_one hF)).1 i hi).self_of_nhds

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨real_root_ne (by nlinarith), real_root_ne (by nlinarith)⟩
              | exact Or.inl (real_pow_ne _ (by nlinarith))
              | positivity))

/-- 4.7.8 #16 fails over `ℝ` at `b = 0`, `m = -1`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rule18_fractional_counterexample_real : ¬rule18.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined rule18 h
    (fun s => if s = "b" then 0 else if s = "m" then -1 else 1)
    (by real_defined [rule18, Toolkit.section4_7StatedCounterexamplesMore_halves, Toolkit.section4_7StatedCounterexamplesMore_rats, Toolkit.thirds, Toolkit.defs_more, Toolkit.more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule18, h0, h0.ne', pow_pos h0 2, Toolkit.section4_7StatedCounterexamplesMore_halves, Toolkit.section4_7StatedCounterexamplesMore_rats, Toolkit.thirds,
        Toolkit.defs_more, Toolkit.more_vals])
  real_defined [rule18, substAtF, List.lookup, Toolkit.root_one, Toolkit.section4_7StatedCounterexamplesMore_halves, Toolkit.section4_7StatedCounterexamplesMore_rats,
    Toolkit.thirds, Toolkit.defs_more, Toolkit.more_vals] at hΦ

end

end OSR.Rubi.S4_7_8
