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
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.IntegrationRec
public import OSR.Toolkit.IntegrationRec10
public import OSR.Toolkit.IntegrationRec13
public import OSR.Toolkit.IntegrationRec40
public import OSR.Toolkit.IntegrationRec48
public import OSR.Toolkit.IntegrationRec93
public import OSR.Toolkit.IntegrationRec99
public import OSR.Toolkit.Lp62Cx28
public import OSR.Toolkit.Lp62Cx30
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section1_2_1_2
public import OSR.Toolkit.Statements.IntegrationRec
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

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_2

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (d + e x) (a + b x + c x^2)^p, when 2 c (p + 1) ≠ 0 -/
def listRule13_linearTimesTrinomialPowerNondegenerate : CRule where
  id := "integration.linear_times_trinomial_power_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0), .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9112
  description := "∫ (d + e x) (a + b x + c x^2)^p, when 2 c (p + 1) ≠ 0"
  provenance := S1.Helpers.integrationRec93_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:13" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#13"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.linear_times_trinomial_power_nondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerCalc`. -/
theorem quadratic_linTrinomPowNondeg_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) (K : FractionalPower.PowerCalc I P) :
    FractionalPower.AntiderivRecHoldsF I P "x" listRule13_linearTimesTrinomialPowerNondegenerate.conditions listRule13_linearTimesTrinomialPowerNondegenerate.body
      listRule13_linearTimesTrinomialPowerNondegenerate.result listRule13_linearTimesTrinomialPowerNondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule13_linearTimesTrinomialPowerNondegenerate, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, -, ⟨hc, hp1⟩, -⟩ := hcs
  refine ⟨hF, fun Φ h1 => ⟨⟨⟨hF.mono fun v hv => K.defined_add_one hv, Or.inl ⟨hc, hp1⟩⟩, Or.inl hc⟩, ?_⟩⟩
  have hQ0 := hF.self_of_nhds
  have hq : HasDerivAt (fun v => a + b * v + c * P.pow v 2) (b + c * (2 * t)) t := by
    have h : (fun v => a + b * v + c * P.pow v 2) = fun v => a + b * v + c * v ^ 2 :=
      funext fun v => by rw [K.pow_two]
    rw [h]
    convert (((hasDerivAt_id' t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c) using 1
    simp
  have hD := K.hasDerivAt_comp (f := fun v => a + b * v + c * P.pow v 2) (K.defined_add_one hQ0) hq
  have hi1 := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero two_ne_zero hc) hp1)
  have hi2 := K.mul_pow_neg_one (mul_ne_zero (two_ne_zero (α := 𝕜)) hc)
  convert ((hD.const_mul e).mul_const (P.pow (2 * c * (p + 1)) (-1))).add
    (h1.const_mul ((2 * c * d + -(b * e)) * P.pow (2 * c) (-1))) using 1
  generalize P.pow (2 * c * (p + 1)) (-1) = D1 at hi1 ⊢
  generalize P.pow (2 * c) (-1) = D2 at hi2 ⊢
  simp only [add_sub_cancel_right]
  generalize P.pow (a + b * t + c * P.pow t 2) p = X
  linear_combination (-(X * e * (b + 2 * c * t) * D2)) * hi1 +
    (X * e * (b + 2 * c * t) * (p + 1) * D1 - X * (d + e * t)) * hi2

theorem listRule13_linearTimesTrinomialPowerNondegenerate_fractional_real : listRule13_linearTimesTrinomialPowerNondegenerate.HoldsF .real :=
  quadratic_linTrinomPowNondeg_holds Interp.real FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

theorem listRule13_linearTimesTrinomialPowerNondegenerate_fractional_complex : listRule13_linearTimesTrinomialPowerNondegenerate.HoldsF .complex :=
  quadratic_linTrinomPowNondeg_holds Interp.complex FractionalPower.PowerExt.complex FractionalPower.PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and a residual integrand is undefined there (Lean theorem OSR.Lp62Cx28.rubi1212r122_counterexample_complex). -/
theorem rule82_counterexample_complex : ¬ rule82.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule82.conditions rule82.body rule82.result rule82.integrals
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_integrand (fun s => if s = "c" then (-1 : ℂ) else if s = "d" then (-1 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "c" then (-1 : ℂ) else if s = "d" then (-1 : ℂ) else 0) (1 : ℂ) rule82.body (by simp [rule82, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx28_cx_sqrt_eq_zero, Toolkit.lp62Cx28_cx_sqrt_one, Toolkit.lp62Cx28_cx_sqrt_2, Toolkit.lp62Cx28_cx_sqrt_inv_2, Toolkit.lp62Cx28_cx_sqrt_3, Toolkit.lp62Cx28_cx_sqrt_inv_3, Toolkit.lp62Cx28_cx_sqrt_4, Toolkit.lp62Cx28_cx_sqrt_inv_4, Toolkit.lp62Cx28_cx_sqrt_5, Toolkit.lp62Cx28_cx_sqrt_inv_5, Toolkit.lp62Cx28_cx_sqrt_6, Toolkit.lp62Cx28_cx_sqrt_inv_6, Toolkit.lp62Cx28_cx_sqrt_7, Toolkit.lp62Cx28_cx_sqrt_inv_7, Toolkit.lp62Cx28_cx_sqrt_8, Toolkit.lp62Cx28_cx_sqrt_inv_8, Toolkit.lp62Cx28_cx_sqrt_9, Toolkit.lp62Cx28_cx_sqrt_inv_9, Toolkit.lp62Cx28_cx_sqrt_10, Toolkit.lp62Cx28_cx_sqrt_inv_10, Toolkit.lp62Cx28_cx_sqrt_11, Toolkit.lp62Cx28_cx_sqrt_inv_11, Toolkit.lp62Cx28_cx_sqrt_12, Toolkit.lp62Cx28_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx28_cx_sqrt_eq_zero, Toolkit.lp62Cx28_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx28_cx_sqrt_2, Toolkit.lp62Cx28_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx28_cx_sqrt_3, Toolkit.lp62Cx28_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx28_cx_sqrt_4, Toolkit.lp62Cx28_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx28_cx_sqrt_5, Toolkit.lp62Cx28_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx28_cx_sqrt_6, Toolkit.lp62Cx28_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx28_cx_sqrt_7, Toolkit.lp62Cx28_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx28_cx_sqrt_8, Toolkit.lp62Cx28_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx28_cx_sqrt_9, Toolkit.lp62Cx28_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx28_cx_sqrt_10, Toolkit.lp62Cx28_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx28_cx_sqrt_11, Toolkit.lp62Cx28_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx28_cx_sqrt_12, Toolkit.lp62Cx28_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule82, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx28_cx_sqrt_eq_zero, Toolkit.lp62Cx28_cx_sqrt_one, Toolkit.lp62Cx28_cx_sqrt_2, Toolkit.lp62Cx28_cx_sqrt_inv_2, Toolkit.lp62Cx28_cx_sqrt_3, Toolkit.lp62Cx28_cx_sqrt_inv_3, Toolkit.lp62Cx28_cx_sqrt_4, Toolkit.lp62Cx28_cx_sqrt_inv_4, Toolkit.lp62Cx28_cx_sqrt_5, Toolkit.lp62Cx28_cx_sqrt_inv_5, Toolkit.lp62Cx28_cx_sqrt_6, Toolkit.lp62Cx28_cx_sqrt_inv_6, Toolkit.lp62Cx28_cx_sqrt_7, Toolkit.lp62Cx28_cx_sqrt_inv_7, Toolkit.lp62Cx28_cx_sqrt_8, Toolkit.lp62Cx28_cx_sqrt_inv_8, Toolkit.lp62Cx28_cx_sqrt_9, Toolkit.lp62Cx28_cx_sqrt_inv_9, Toolkit.lp62Cx28_cx_sqrt_10, Toolkit.lp62Cx28_cx_sqrt_inv_10, Toolkit.lp62Cx28_cx_sqrt_11, Toolkit.lp62Cx28_cx_sqrt_inv_11, Toolkit.lp62Cx28_cx_sqrt_12, Toolkit.lp62Cx28_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx28_cx_sqrt_eq_zero, Toolkit.lp62Cx28_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx28_cx_sqrt_2, Toolkit.lp62Cx28_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx28_cx_sqrt_3, Toolkit.lp62Cx28_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx28_cx_sqrt_4, Toolkit.lp62Cx28_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx28_cx_sqrt_5, Toolkit.lp62Cx28_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx28_cx_sqrt_6, Toolkit.lp62Cx28_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx28_cx_sqrt_7, Toolkit.lp62Cx28_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx28_cx_sqrt_8, Toolkit.lp62Cx28_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx28_cx_sqrt_9, Toolkit.lp62Cx28_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx28_cx_sqrt_10, Toolkit.lp62Cx28_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx28_cx_sqrt_11, Toolkit.lp62Cx28_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx28_cx_sqrt_12, Toolkit.lp62Cx28_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done)))) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rule82, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx28_cx_sqrt_eq_zero, Toolkit.lp62Cx28_cx_sqrt_one, Toolkit.lp62Cx28_cx_sqrt_2, Toolkit.lp62Cx28_cx_sqrt_inv_2, Toolkit.lp62Cx28_cx_sqrt_3, Toolkit.lp62Cx28_cx_sqrt_inv_3, Toolkit.lp62Cx28_cx_sqrt_4, Toolkit.lp62Cx28_cx_sqrt_inv_4, Toolkit.lp62Cx28_cx_sqrt_5, Toolkit.lp62Cx28_cx_sqrt_inv_5, Toolkit.lp62Cx28_cx_sqrt_6, Toolkit.lp62Cx28_cx_sqrt_inv_6, Toolkit.lp62Cx28_cx_sqrt_7, Toolkit.lp62Cx28_cx_sqrt_inv_7, Toolkit.lp62Cx28_cx_sqrt_8, Toolkit.lp62Cx28_cx_sqrt_inv_8, Toolkit.lp62Cx28_cx_sqrt_9, Toolkit.lp62Cx28_cx_sqrt_inv_9, Toolkit.lp62Cx28_cx_sqrt_10, Toolkit.lp62Cx28_cx_sqrt_inv_10, Toolkit.lp62Cx28_cx_sqrt_11, Toolkit.lp62Cx28_cx_sqrt_inv_11, Toolkit.lp62Cx28_cx_sqrt_12, Toolkit.lp62Cx28_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx28_cx_sqrt_eq_zero, Toolkit.lp62Cx28_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx28_cx_sqrt_2, Toolkit.lp62Cx28_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx28_cx_sqrt_3, Toolkit.lp62Cx28_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx28_cx_sqrt_4, Toolkit.lp62Cx28_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx28_cx_sqrt_5, Toolkit.lp62Cx28_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx28_cx_sqrt_6, Toolkit.lp62Cx28_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx28_cx_sqrt_7, Toolkit.lp62Cx28_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx28_cx_sqrt_8, Toolkit.lp62Cx28_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx28_cx_sqrt_9, Toolkit.lp62Cx28_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx28_cx_sqrt_10, Toolkit.lp62Cx28_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx28_cx_sqrt_11, Toolkit.lp62Cx28_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx28_cx_sqrt_12, Toolkit.lp62Cx28_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp [rule82, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx28_cx_sqrt_eq_zero, Toolkit.lp62Cx28_cx_sqrt_one, Toolkit.lp62Cx28_cx_sqrt_2, Toolkit.lp62Cx28_cx_sqrt_inv_2, Toolkit.lp62Cx28_cx_sqrt_3, Toolkit.lp62Cx28_cx_sqrt_inv_3, Toolkit.lp62Cx28_cx_sqrt_4, Toolkit.lp62Cx28_cx_sqrt_inv_4, Toolkit.lp62Cx28_cx_sqrt_5, Toolkit.lp62Cx28_cx_sqrt_inv_5, Toolkit.lp62Cx28_cx_sqrt_6, Toolkit.lp62Cx28_cx_sqrt_inv_6, Toolkit.lp62Cx28_cx_sqrt_7, Toolkit.lp62Cx28_cx_sqrt_inv_7, Toolkit.lp62Cx28_cx_sqrt_8, Toolkit.lp62Cx28_cx_sqrt_inv_8, Toolkit.lp62Cx28_cx_sqrt_9, Toolkit.lp62Cx28_cx_sqrt_inv_9, Toolkit.lp62Cx28_cx_sqrt_10, Toolkit.lp62Cx28_cx_sqrt_inv_10, Toolkit.lp62Cx28_cx_sqrt_11, Toolkit.lp62Cx28_cx_sqrt_inv_11, Toolkit.lp62Cx28_cx_sqrt_12, Toolkit.lp62Cx28_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx28_cx_sqrt_eq_zero, Toolkit.lp62Cx28_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx28_cx_sqrt_2, Toolkit.lp62Cx28_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx28_cx_sqrt_3, Toolkit.lp62Cx28_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx28_cx_sqrt_4, Toolkit.lp62Cx28_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx28_cx_sqrt_5, Toolkit.lp62Cx28_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx28_cx_sqrt_6, Toolkit.lp62Cx28_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx28_cx_sqrt_7, Toolkit.lp62Cx28_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx28_cx_sqrt_8, Toolkit.lp62Cx28_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx28_cx_sqrt_9, Toolkit.lp62Cx28_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx28_cx_sqrt_10, Toolkit.lp62Cx28_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx28_cx_sqrt_11, Toolkit.lp62Cx28_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx28_cx_sqrt_12, Toolkit.lp62Cx28_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and a residual integrand is undefined there (Lean theorem OSR.Lp62Cx30.rubi1212r2_counterexample_complex). -/
theorem listRule2_counterexample_complex : ¬ listRule2.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule2.conditions listRule2.body listRule2.result listRule2.integrals
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_integrand (fun s => 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => 0) (1 : ℂ) listRule2.body (by simp [listRule2, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx30_cx_sqrt_eq_zero, Toolkit.lp62Cx30_cx_sqrt_one, Toolkit.lp62Cx30_cx_sqrt_2, Toolkit.lp62Cx30_cx_sqrt_inv_2, Toolkit.lp62Cx30_cx_sqrt_3, Toolkit.lp62Cx30_cx_sqrt_inv_3, Toolkit.lp62Cx30_cx_sqrt_4, Toolkit.lp62Cx30_cx_sqrt_inv_4, Toolkit.lp62Cx30_cx_sqrt_5, Toolkit.lp62Cx30_cx_sqrt_inv_5, Toolkit.lp62Cx30_cx_sqrt_6, Toolkit.lp62Cx30_cx_sqrt_inv_6, Toolkit.lp62Cx30_cx_sqrt_7, Toolkit.lp62Cx30_cx_sqrt_inv_7, Toolkit.lp62Cx30_cx_sqrt_8, Toolkit.lp62Cx30_cx_sqrt_inv_8, Toolkit.lp62Cx30_cx_sqrt_9, Toolkit.lp62Cx30_cx_sqrt_inv_9, Toolkit.lp62Cx30_cx_sqrt_10, Toolkit.lp62Cx30_cx_sqrt_inv_10, Toolkit.lp62Cx30_cx_sqrt_11, Toolkit.lp62Cx30_cx_sqrt_inv_11, Toolkit.lp62Cx30_cx_sqrt_12, Toolkit.lp62Cx30_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx30_cx_sqrt_eq_zero, Toolkit.lp62Cx30_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx30_cx_sqrt_2, Toolkit.lp62Cx30_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx30_cx_sqrt_3, Toolkit.lp62Cx30_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx30_cx_sqrt_4, Toolkit.lp62Cx30_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx30_cx_sqrt_5, Toolkit.lp62Cx30_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx30_cx_sqrt_6, Toolkit.lp62Cx30_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx30_cx_sqrt_7, Toolkit.lp62Cx30_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx30_cx_sqrt_8, Toolkit.lp62Cx30_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx30_cx_sqrt_9, Toolkit.lp62Cx30_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx30_cx_sqrt_10, Toolkit.lp62Cx30_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx30_cx_sqrt_11, Toolkit.lp62Cx30_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx30_cx_sqrt_12, Toolkit.lp62Cx30_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [listRule2, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx30_cx_sqrt_eq_zero, Toolkit.lp62Cx30_cx_sqrt_one, Toolkit.lp62Cx30_cx_sqrt_2, Toolkit.lp62Cx30_cx_sqrt_inv_2, Toolkit.lp62Cx30_cx_sqrt_3, Toolkit.lp62Cx30_cx_sqrt_inv_3, Toolkit.lp62Cx30_cx_sqrt_4, Toolkit.lp62Cx30_cx_sqrt_inv_4, Toolkit.lp62Cx30_cx_sqrt_5, Toolkit.lp62Cx30_cx_sqrt_inv_5, Toolkit.lp62Cx30_cx_sqrt_6, Toolkit.lp62Cx30_cx_sqrt_inv_6, Toolkit.lp62Cx30_cx_sqrt_7, Toolkit.lp62Cx30_cx_sqrt_inv_7, Toolkit.lp62Cx30_cx_sqrt_8, Toolkit.lp62Cx30_cx_sqrt_inv_8, Toolkit.lp62Cx30_cx_sqrt_9, Toolkit.lp62Cx30_cx_sqrt_inv_9, Toolkit.lp62Cx30_cx_sqrt_10, Toolkit.lp62Cx30_cx_sqrt_inv_10, Toolkit.lp62Cx30_cx_sqrt_11, Toolkit.lp62Cx30_cx_sqrt_inv_11, Toolkit.lp62Cx30_cx_sqrt_12, Toolkit.lp62Cx30_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx30_cx_sqrt_eq_zero, Toolkit.lp62Cx30_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx30_cx_sqrt_2, Toolkit.lp62Cx30_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx30_cx_sqrt_3, Toolkit.lp62Cx30_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx30_cx_sqrt_4, Toolkit.lp62Cx30_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx30_cx_sqrt_5, Toolkit.lp62Cx30_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx30_cx_sqrt_6, Toolkit.lp62Cx30_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx30_cx_sqrt_7, Toolkit.lp62Cx30_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx30_cx_sqrt_8, Toolkit.lp62Cx30_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx30_cx_sqrt_9, Toolkit.lp62Cx30_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx30_cx_sqrt_10, Toolkit.lp62Cx30_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx30_cx_sqrt_11, Toolkit.lp62Cx30_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx30_cx_sqrt_12, Toolkit.lp62Cx30_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done)))) ⟨_, List.mem_cons_self, ?_⟩
  · simp [listRule2, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx30_cx_sqrt_eq_zero, Toolkit.lp62Cx30_cx_sqrt_one, Toolkit.lp62Cx30_cx_sqrt_2, Toolkit.lp62Cx30_cx_sqrt_inv_2, Toolkit.lp62Cx30_cx_sqrt_3, Toolkit.lp62Cx30_cx_sqrt_inv_3, Toolkit.lp62Cx30_cx_sqrt_4, Toolkit.lp62Cx30_cx_sqrt_inv_4, Toolkit.lp62Cx30_cx_sqrt_5, Toolkit.lp62Cx30_cx_sqrt_inv_5, Toolkit.lp62Cx30_cx_sqrt_6, Toolkit.lp62Cx30_cx_sqrt_inv_6, Toolkit.lp62Cx30_cx_sqrt_7, Toolkit.lp62Cx30_cx_sqrt_inv_7, Toolkit.lp62Cx30_cx_sqrt_8, Toolkit.lp62Cx30_cx_sqrt_inv_8, Toolkit.lp62Cx30_cx_sqrt_9, Toolkit.lp62Cx30_cx_sqrt_inv_9, Toolkit.lp62Cx30_cx_sqrt_10, Toolkit.lp62Cx30_cx_sqrt_inv_10, Toolkit.lp62Cx30_cx_sqrt_11, Toolkit.lp62Cx30_cx_sqrt_inv_11, Toolkit.lp62Cx30_cx_sqrt_12, Toolkit.lp62Cx30_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx30_cx_sqrt_eq_zero, Toolkit.lp62Cx30_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx30_cx_sqrt_2, Toolkit.lp62Cx30_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx30_cx_sqrt_3, Toolkit.lp62Cx30_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx30_cx_sqrt_4, Toolkit.lp62Cx30_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx30_cx_sqrt_5, Toolkit.lp62Cx30_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx30_cx_sqrt_6, Toolkit.lp62Cx30_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx30_cx_sqrt_7, Toolkit.lp62Cx30_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx30_cx_sqrt_8, Toolkit.lp62Cx30_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx30_cx_sqrt_9, Toolkit.lp62Cx30_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx30_cx_sqrt_10, Toolkit.lp62Cx30_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx30_cx_sqrt_11, Toolkit.lp62Cx30_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx30_cx_sqrt_12, Toolkit.lp62Cx30_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp [listRule2, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx30_cx_sqrt_eq_zero, Toolkit.lp62Cx30_cx_sqrt_one, Toolkit.lp62Cx30_cx_sqrt_2, Toolkit.lp62Cx30_cx_sqrt_inv_2, Toolkit.lp62Cx30_cx_sqrt_3, Toolkit.lp62Cx30_cx_sqrt_inv_3, Toolkit.lp62Cx30_cx_sqrt_4, Toolkit.lp62Cx30_cx_sqrt_inv_4, Toolkit.lp62Cx30_cx_sqrt_5, Toolkit.lp62Cx30_cx_sqrt_inv_5, Toolkit.lp62Cx30_cx_sqrt_6, Toolkit.lp62Cx30_cx_sqrt_inv_6, Toolkit.lp62Cx30_cx_sqrt_7, Toolkit.lp62Cx30_cx_sqrt_inv_7, Toolkit.lp62Cx30_cx_sqrt_8, Toolkit.lp62Cx30_cx_sqrt_inv_8, Toolkit.lp62Cx30_cx_sqrt_9, Toolkit.lp62Cx30_cx_sqrt_inv_9, Toolkit.lp62Cx30_cx_sqrt_10, Toolkit.lp62Cx30_cx_sqrt_inv_10, Toolkit.lp62Cx30_cx_sqrt_11, Toolkit.lp62Cx30_cx_sqrt_inv_11, Toolkit.lp62Cx30_cx_sqrt_12, Toolkit.lp62Cx30_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx30_cx_sqrt_eq_zero, Toolkit.lp62Cx30_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx30_cx_sqrt_2, Toolkit.lp62Cx30_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx30_cx_sqrt_3, Toolkit.lp62Cx30_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx30_cx_sqrt_4, Toolkit.lp62Cx30_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx30_cx_sqrt_5, Toolkit.lp62Cx30_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx30_cx_sqrt_6, Toolkit.lp62Cx30_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx30_cx_sqrt_7, Toolkit.lp62Cx30_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx30_cx_sqrt_8, Toolkit.lp62Cx30_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx30_cx_sqrt_9, Toolkit.lp62Cx30_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx30_cx_sqrt_10, Toolkit.lp62Cx30_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx30_cx_sqrt_11, Toolkit.lp62Cx30_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx30_cx_sqrt_12, Toolkit.lp62Cx30_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem listRule13_linearTimesTrinomialPowerCubic_real : listRule13_linearTimesTrinomialPowerCubic.Holds .real :=
  cubic_holds Calc.real listRule13_linearTimesTrinomialPowerCubic.conditions (by simp [listRule13_linearTimesTrinomialPowerCubic])

theorem listRule13_linearTimesTrinomialPowerCubic_complex : listRule13_linearTimesTrinomialPowerCubic.Holds .complex :=
  cubic_holds Calc.complex listRule13_linearTimesTrinomialPowerCubic.conditions (by simp [listRule13_linearTimesTrinomialPowerCubic])

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem listRule13_linearTimesTrinomialPowerHermite_real : listRule13_linearTimesTrinomialPowerHermite.Holds .real :=
  raiseQuadratic Calc.real listRule13_linearTimesTrinomialPowerHermite.conditions (by simp [listRule13_linearTimesTrinomialPowerHermite]) (by simp [listRule13_linearTimesTrinomialPowerHermite])

theorem listRule13_linearTimesTrinomialPowerHermite_complex : listRule13_linearTimesTrinomialPowerHermite.Holds .complex :=
  raiseQuadratic Calc.complex listRule13_linearTimesTrinomialPowerHermite.conditions (by simp [listRule13_linearTimesTrinomialPowerHermite]) (by simp [listRule13_linearTimesTrinomialPowerHermite])

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_2_1_2_r2 with non-degeneracy conditions (numerically checked) -/
def listRule2_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_2_r2_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "p")) (.gt (.var "d") (.int 0)),
    .or (.int (.var "p")) (.int (.app2 .add (.var "m") (.var "p"))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 18601
  description := "RUBI 1.2.1.2 #2"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:2" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#2"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **Counterexample** to `listRule14_linearTimesQuadraticPower`: at `a = 1` and the other
metavariables `0` the condition `p ≠ -1` holds and the integrand is defined
everywhere, but `(2 c (p + 1))^(-1)` is not. -/
theorem linearQuadPow_not (I : Interp 𝕜) :
    ¬ AntiderivRecHolds I "x" listRule14_linearTimesQuadraticPower.conditions listRule14_linearTimesQuadraticPower.body listRule14_linearTimesQuadraticPower.result
      listRule14_linearTimesQuadraticPower.integrals := by
  refine not_antiderivRecHolds_result (fun s => if s = "a" then 1 else 0) 0
    (by simp [listRule14_linearTimesQuadraticPower, Cond.Holds, Defined, eval]) (Eventually.of_forall fun _ => ?_)
    (fun _ w => w * 1) ?_ ?_
  · simp [listRule14_linearTimesQuadraticPower, Defined, eval, Toolkit.integrationRec_toInt?_zero, Toolkit.integrationRec_toInt?_two]
  · simp only [listRule14_linearTimesQuadraticPower, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    simpa [eval, Toolkit.integrationRec_toInt?_zero, Toolkit.integrationRec_toInt?_two] using hasDerivAt_mul_const (1 : 𝕜)
  · intro h
    simp only [listRule14_linearTimesQuadraticPower, Defined, eval, Interp.toInt?_cast] at h
    simp [recEnv] at h

/-- counterexample: at a = 1 and the other metavariables 0 the condition p ≠ -1 holds and the integrand is defined everywhere, but (2 c (p + 1))^(-1) is not (Lean theorems linearQuadPow_counterexample_real and linearQuadPow_counterexample_complex). The rule needs c ≠ 0, which this migration does not add. -/
theorem listRule14_linearTimesQuadraticPower_counterexample_real : ¬ listRule14_linearTimesQuadraticPower.Holds .real :=
  linearQuadPow_not Interp.real

/-- counterexample: at a = 1 and the other metavariables 0 the condition p ≠ -1 holds and the integrand is defined everywhere, but (2 c (p + 1))^(-1) is not (Lean theorems linearQuadPow_counterexample_real and linearQuadPow_counterexample_complex). The rule needs c ≠ 0, which this migration does not add. -/
theorem listRule14_linearTimesQuadraticPower_counterexample_complex : ¬ listRule14_linearTimesQuadraticPower.Holds .complex :=
  linearQuadPow_not Interp.complex

/-- **Counterexample** to `listRule13_linearTimesTrinomialPower`: at `b = e = 1` and the other
metavariables `0` the conditions hold and the integrand is defined everywhere,
but `(2 c (p + 1))^(-1)` is not. -/
theorem linTrinomPow_not (I : Interp 𝕜) :
    ¬ AntiderivRecHolds I "x" listRule13_linearTimesTrinomialPower.conditions listRule13_linearTimesTrinomialPower.body listRule13_linearTimesTrinomialPower.result
      listRule13_linearTimesTrinomialPower.integrals := by
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "e" then 1 else 0) 0
    (by simp [listRule13_linearTimesTrinomialPower, Cond.Holds, Defined, eval]) (Eventually.of_forall fun _ => ?_)
    (fun _ w => w * eval I (Function.update (fun s => if s = "b" ∨ s = "e" then 1 else 0) "x" 0)
      (.pow Toolkit.Statements.Helpers.trinom (Toolkit.Statements.Helpers.integrationRec_v "p"))) ?_ ?_
  · simp [listRule13_linearTimesTrinomialPower, Defined, eval, Toolkit.integrationRec_toInt?_zero, Toolkit.integrationRec_toInt?_two]
  · simp only [listRule13_linearTimesTrinomialPower, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact hasDerivAt_mul_const _
  · intro h
    simp only [listRule13_linearTimesTrinomialPower, Defined, eval, Interp.toInt?_cast] at h
    simp [recEnv] at h

/-- counterexample: at b = e = 1 and the other metavariables 0 the conditions 2 c d - b e ≠ 0 and p ≠ -1 hold and the integrand is defined everywhere, but (2 c (p + 1))^(-1) is not (Lean theorems linTrinomPow_counterexample_real and linTrinomPow_counterexample_complex). The rule needs c ≠ 0, which this migration does not add. -/
theorem listRule13_linearTimesTrinomialPower_counterexample_real : ¬ listRule13_linearTimesTrinomialPower.Holds .real :=
  linTrinomPow_not Interp.real

/-- counterexample: at b = e = 1 and the other metavariables 0 the conditions 2 c d - b e ≠ 0 and p ≠ -1 hold and the integrand is defined everywhere, but (2 c (p + 1))^(-1) is not (Lean theorems linTrinomPow_counterexample_real and linTrinomPow_counterexample_complex). The rule needs c ≠ 0, which this migration does not add. -/
theorem listRule13_linearTimesTrinomialPower_counterexample_complex : ¬ listRule13_linearTimesTrinomialPower.Holds .complex :=
  linTrinomPow_not Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- With `L = b d - 2 a e + (2 c d - b e) x`, `L Q' - 2 (2 c d - b e) Q = (b² - 4 a c) (d + e x)`
for `Q = a + b x + c x²`, so `∫ (d + e x) Qᵖ` reduces to `∫ Qᵖ⁺¹` for `p < -1`. -/
theorem linQuadPowReduce_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule11.conditions listRule11.body
      listRule11.result listRule11.integrals := by
  intro env hcond t hF
  have hgp := hcond (.gt (.int (-1)) (.var "p")) (by simp [listRule11])
  have hnD := hcond (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
    (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [listRule11])
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule11, Defined, eval, hkp] at h
  have hp := Toolkit.integrationRec10_toInt?_val hkp
  have hplt : p < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((p : ℚ) : 𝕜) ((-1 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast]; push_cast; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have hD : env "b" ^ 2 - 4 * env "a" * env "c" ≠ 0 := by
    have := hnD.2.2
    simp [eval, Toolkit.integrationRec10_toInt?_2 I] at this
    intro h; apply this; linear_combination h
  have hp1 : (p : 𝕜) + 1 ≠ 0 := by
    have : (p : 𝕜) + 1 = ((p + 1 : ℤ) : 𝕜) := by push_cast; ring
    rw [this]; exact_mod_cast (show p + 1 ≠ 0 by omega)
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have e1 : I.toInt? ((p : 𝕜) + 1) = some (p + 1) := T _ _ (by push_cast; ring)
  set Q : 𝕜 → 𝕜 := fun w => env "a" + env "b" * w + env "c" * w ^ 2 with hQdef
  have hQ : ∀ w, Defined I (Function.update env "x" w) listRule11.body → Q w ≠ 0 := by
    intro w h
    simp [listRule11, Defined, eval, hkp, Toolkit.integrationRec10_toInt?_2 I] at h
    first | exact h (by omega) | exact h.2 (by omega) | exact h.2.2 (by omega)
  have hQt := hQ t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule11, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw0 := hQ w hw
    simp [Defined, eval, hp, e1, Toolkit.integrationRec10_toInt?_2 I, I.toInt?_cast]
    intro _; exact hw0
  · filter_upwards [hF] with w hw
    have hw0 := hQ w hw
    simp [listRule11, Defined, eval, recEnv, Toolkit.integrationRec10_toInt?_m1 I, Toolkit.integrationRec10_toInt?_2 I, hp, e1, I.toInt?_cast]
    have hD2 : ¬ env "b" ^ 2 + -(4 * env "a" * env "c") = 0 := fun h => hD (by linear_combination h)
    exact ⟨⟨⟨hp1, hD2⟩, fun _ => hw0⟩, hp1, hD2⟩
  · simp only [listRule11, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hK : ((p : 𝕜) + 1) * (env "b" ^ 2 + -(4 * env "a" * env "c")) ≠ 0 :=
      mul_ne_zero hp1 (fun h => hD (by linear_combination h))
    have hfun : (fun w => eval I (recEnv env (listRule11.integrals.map (·.1)) Φ "x" w)
        listRule11.result) = fun w =>
          (env "b" * env "d" + -(2 * env "a" * env "e") + (2 * env "c" * env "d" + -(env "b" * env "e")) * w) *
            (((p : 𝕜) + 1) * (env "b" ^ 2 + -(4 * env "a" * env "c")))⁻¹ * Q w ^ (p + 1) +
          -(2 * (p : 𝕜) + 3) * (2 * env "c" * env "d" + -(env "b" * env "e")) *
            (((p : 𝕜) + 1) * (env "b" ^ 2 + -(4 * env "a" * env "c")))⁻¹ * Φ "I1" w := by
      funext w
      simp [listRule11, eval, recEnv, Toolkit.integrationRec10_toInt?_m1 I, Toolkit.integrationRec10_toInt?_2 I, hp, e1, I.toInt?_cast, hQdef]
      try ring_nf
      try simp
    rw [hfun]
    have hQd : HasDerivAt Q (env "b" + 2 * env "c" * t) t := by
      have := (((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")).add
        ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | rfl | (simp; ring)
    have hZ : HasDerivAt (fun w => Q w ^ (p + 1))
        (((p : 𝕜) + 1) * Q t ^ p * (env "b" + 2 * env "c" * t)) t := by
      have := (hasDerivAt_zpow (p + 1) (Q t) (Or.inl hQt)).comp t hQd
      convert this using 1 <;> first | rfl | (rw [add_sub_cancel_right]; push_cast; ring)
    have hL : HasDerivAt (fun w : 𝕜 => env "b" * env "d" + -(2 * env "a" * env "e") +
        (2 * env "c" * env "d" + -(env "b" * env "e")) * w)
        (2 * env "c" * env "d" + -(env "b" * env "e")) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * env "c" * env "d" + -(env "b" * env "e"))).const_add
        (env "b" * env "d" + -(2 * env "a" * env "e"))
    refine (((hL.mul_const _).mul hZ).add (hΦ.const_mul _)).congr_deriv ?_
    simp [listRule11, eval, Toolkit.integrationRec10_toInt?_2 I, hp, e1, I.toInt?_cast]
    simp only [show env "a" + env "b" * t + env "c" * t ^ 2 = Q t from rfl, zpow_add_one₀ hQt]
    have hQv : Q t = env "a" + env "b" * t + env "c" * t ^ 2 := rfl
    have hDi := mul_inv_cancel₀ (show env "b" ^ 2 + -(4 * env "a" * env "c") ≠ 0 from
      fun h => hD (by linear_combination h))
    have hPi := mul_inv_cancel₀ hp1
    linear_combination (Q t ^ p * (env "d" + env "e" * t) * ((p : 𝕜) + 1) * ((p : 𝕜) + 1)⁻¹) * hDi +
      Q t ^ p * (env "d" + env "e" * t) * hPi +
      (-2 * (2 * env "c" * env "d" - env "b" * env "e") * ((p : 𝕜) + 1) *
        (((p : 𝕜) + 1) * (env "b" ^ 2 + -(4 * env "a" * env "c")))⁻¹ * Q t ^ p) * hQv

theorem listRule11_real : listRule11.Holds .real :=
  linQuadPowReduce_holds Interp.real Interp.real_lt_rat

theorem listRule11_complex : listRule11.Holds .complex :=
  linQuadPowReduce_holds Interp.complex Interp.complex_lt_rat

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at b = 1, e = 1, m = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1212r1_counterexample_real and rubi1212r1_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule1_counterexample_real : ¬ listRule1.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule1.conditions listRule1.body listRule1.result listRule1.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "b" ∨ s = "e" ∨ s = "m" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [listRule1, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [listRule1, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨listRule1.integrals[0]!, by simp [listRule1], ?_⟩
  intro h
  simp [listRule1, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at b = 1, e = 1, m = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1212r1_counterexample_real and rubi1212r1_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule1_counterexample_complex : ¬ listRule1.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule1.conditions listRule1.body listRule1.result listRule1.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "b" ∨ s = "e" ∨ s = "m" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [listRule1, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [listRule1, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨listRule1.integrals[0]!, by simp [listRule1], ?_⟩
  intro h
  simp [listRule1, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at d = 1, e = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1212r4_counterexample_real and rubi1212r4_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule4_counterexample_real : ¬ listRule4.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" listRule4.conditions listRule4.body listRule4.result
  refine not_antiderivHoldsUnder (fun s => if s = "d" ∨ s = "e" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [listRule4, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (Eventually.of_forall fun w => by simp [listRule4, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4]) ?_
  intro h
  simp [listRule4, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at d = 1, e = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1212r4_counterexample_real and rubi1212r4_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule4_counterexample_complex : ¬ listRule4.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" listRule4.conditions listRule4.body listRule4.result
  refine not_antiderivHoldsUnder (fun s => if s = "d" ∨ s = "e" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [listRule4, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (Eventually.of_forall fun w => by simp [listRule4, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4]) ?_
  intro h
  simp [listRule4, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at b = 1, e = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1212r5_counterexample_real and rubi1212r5_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule5_counterexample_real : ¬ listRule5.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule5.conditions listRule5.body listRule5.result listRule5.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "b" ∨ s = "e" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [listRule5, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [listRule5, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨listRule5.integrals[0]!, by simp [listRule5], ?_⟩
  intro h
  simp [listRule5, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at b = 1, e = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1212r5_counterexample_real and rubi1212r5_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule5_counterexample_complex : ¬ listRule5.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule5.conditions listRule5.body listRule5.result listRule5.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "b" ∨ s = "e" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [listRule5, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [listRule5, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨listRule5.integrals[0]!, by simp [listRule5], ?_⟩
  intro h
  simp [listRule5, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at c = -1, d = -1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the integrand of the first integral in the result is not defined at x = 1 (Lean theorem rubi1212r122_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule82_counterexample_real : ¬ rule82.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule82.conditions rule82.body rule82.result rule82.integrals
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
  refine not_antiderivRecHolds_integrand (fun s => if s = "c" then (-1 : ℝ) else if s = "d" then (-1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule82, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule82, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rule82, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [rule82, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: with every metavariable 0 the conditions hold and the integrand is defined near x = 1, but the integrand of the first integral in the result is not defined at x = 1 (Lean theorem rubi1212r2_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule2_counterexample_real : ¬ listRule2.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule2.conditions listRule2.body listRule2.result listRule2.integrals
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
  refine not_antiderivRecHolds_integrand (fun s => 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [listRule2, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [listRule2, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [listRule2, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [listRule2, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem listRule2_nondegenerate_real : listRule2_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" listRule2_nondegenerate.conditions listRule2_nondegenerate.body
    listRule2_nondegenerate.result listRule2_nondegenerate.integrals
  intro env hc t hF
  have h0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [listRule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h1 : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [listRule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, S1_2_1.iv2R] using h
  have hfac : ∀ w, env "a" + env "c" * w ^ 2 = (env "d" + env "e" * w) *
      (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w) := by
    intro w
    field_simp
    first
    | linear_combination w * hrel
    | linear_combination (-w) * hrel
  rcases hkkm : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule2_nondegenerate, Defined, eval, Interp.real, hkkm, S1_2_1.iv2R] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule2_nondegenerate, Defined, eval, Interp.real, hkkm, hkkp, S1_2_1.iv2R] at h
  have emp : intValue? (env "m" + env "p") = some (km + kp) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkkm,
        (intValue?_eq _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) listRule2_nondegenerate.body →
      (km < 0 → env "d" + env "e" * w ≠ 0) ∧ (kp < 0 → env "a" + env "c" * w ^ 2 ≠ 0) := by
    intro w h
    simp [listRule2_nondegenerate, Defined, eval, Interp.real, hkkm, hkkp, S1_2_1.iv2R] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hL, hQ⟩ := hD w hw
    have hQLM : env "a" + env "c" * w ^ 2 ≠ 0 → env "d" + env "e" * w ≠ 0 ∧ env "a" * (env "d")⁻¹ +
        env "c" * (env "e")⁻¹ * w ≠ 0 := fun h => by
      rw [hfac w] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have f1 : km + kp < 0 → env "d" + env "e" * w ≠ 0 := fun h => by
      by_cases hm : km < 0
      · exact hL hm
      · exact (hQLM (hQ (by omega))).1
    have f2 := fun h => (hQLM (hQ h)).2
    simp [Defined, eval, Interp.real, hkkp, emp, S1_2_1.ivm1R]
    tauto
  · filter_upwards with w
    simp [listRule2_nondegenerate, Defined, recEnv]
  · simp only [listRule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (km + kp) *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t) ^ kp) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkkp, emp, S1_2_1.ivm1R]
    have hfun : (fun w => eval Interp.real (recEnv env (listRule2_nondegenerate.integrals.map (·.1)) Φ
        "x" w) listRule2_nondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [listRule2_nondegenerate, eval, recEnv]
    have hEF : eval Interp.real (Function.update env "x" t) listRule2_nondegenerate.body =
        (env "d" + env "e" * t) ^ km * (env "a" + env "c" * t ^ 2) ^ kp := by
      simp [listRule2_nondegenerate, eval, Interp.real, hkkm, hkkp, S1_2_1.iv2R]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨hL, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "c" * t ^ 2 ≠ 0 → env "d" + env "e" * t ≠ 0 ∧ env "a" * (env "d")⁻¹ +
        env "c" * (env "e")⁻¹ * t ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "d" + env "e" * t) ^ km * (env "d" + env "e" * t) ^ kp =
        (env "d" + env "e" * t) ^ (km + kp) := by
      apply S1_2_1.zmerge
      by_cases hL0 : env "d" + env "e" * t = 0
      · right
        constructor
        · by_contra hm; exact hL (by omega) hL0
        · by_contra hp; exact (hQLM (hQ (by omega))).1 hL0
      · exact Or.inl hL0
    rw [hfac t, mul_zpow, ← hmerge]
    ring

theorem listRule2_nondegenerate_complex : listRule2_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" listRule2_nondegenerate.conditions listRule2_nondegenerate.body
    listRule2_nondegenerate.result listRule2_nondegenerate.integrals
  intro env hc t hF
  have h0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [listRule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h1 : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [listRule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, S1_2_1.iv2C] using h
  have hfac : ∀ w, env "a" + env "c" * w ^ 2 = (env "d" + env "e" * w) *
      (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w) := by
    intro w
    field_simp
    first
    | linear_combination w * hrel
    | linear_combination (-w) * hrel
  rcases hkkm : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule2_nondegenerate, Defined, eval, Interp.complex, hkkm, S1_2_1.iv2C] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule2_nondegenerate, Defined, eval, Interp.complex, hkkm, hkkp, S1_2_1.iv2C] at h
  have emp : intValue? (env "m" + env "p") = some (km + kp) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkkm,
        (intValue?_eq _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) listRule2_nondegenerate.body →
      (km < 0 → env "d" + env "e" * w ≠ 0) ∧ (kp < 0 → env "a" + env "c" * w ^ 2 ≠ 0) := by
    intro w h
    simp [listRule2_nondegenerate, Defined, eval, Interp.complex, hkkm, hkkp, S1_2_1.iv2C] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hL, hQ⟩ := hD w hw
    have hQLM : env "a" + env "c" * w ^ 2 ≠ 0 → env "d" + env "e" * w ≠ 0 ∧ env "a" * (env "d")⁻¹ +
        env "c" * (env "e")⁻¹ * w ≠ 0 := fun h => by
      rw [hfac w] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have f1 : km + kp < 0 → env "d" + env "e" * w ≠ 0 := fun h => by
      by_cases hm : km < 0
      · exact hL hm
      · exact (hQLM (hQ (by omega))).1
    have f2 := fun h => (hQLM (hQ h)).2
    simp [Defined, eval, Interp.complex, hkkp, emp, S1_2_1.ivm1C]
    tauto
  · filter_upwards with w
    simp [listRule2_nondegenerate, Defined, recEnv]
  · simp only [listRule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (km + kp) *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t) ^ kp) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkkp, emp, S1_2_1.ivm1C]
    have hfun : (fun w => eval Interp.complex (recEnv env (listRule2_nondegenerate.integrals.map (·.1)) Φ
        "x" w) listRule2_nondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [listRule2_nondegenerate, eval, recEnv]
    have hEF : eval Interp.complex (Function.update env "x" t) listRule2_nondegenerate.body =
        (env "d" + env "e" * t) ^ km * (env "a" + env "c" * t ^ 2) ^ kp := by
      simp [listRule2_nondegenerate, eval, Interp.complex, hkkm, hkkp, S1_2_1.iv2C]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨hL, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "c" * t ^ 2 ≠ 0 → env "d" + env "e" * t ≠ 0 ∧ env "a" * (env "d")⁻¹ +
        env "c" * (env "e")⁻¹ * t ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "d" + env "e" * t) ^ km * (env "d" + env "e" * t) ^ kp =
        (env "d" + env "e" * t) ^ (km + kp) := by
      apply S1_2_1.zmerge
      by_cases hL0 : env "d" + env "e" * t = 0
      · right
        constructor
        · by_contra hm; exact hL (by omega) hL0
        · by_contra hp; exact (hQLM (hQ (by omega))).1 hL0
      · exact Or.inl hL0
    rw [hfac t, mul_zpow, ← hmerge]
    ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.2 #4 when b (p + 1) ≠ 0 -/
def listRule4_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_2_r4_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 7100
  description := "RUBI 1.2.1.2 #4 when b (p + 1) ≠ 0"
  provenance := S1_2_1.Helpers.integrationRec40_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:4" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#4"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.2 #4** with `b (p + 1) ≠ 0`. -/
theorem rubi1212r4Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" listRule4_nondegenerate.conditions listRule4_nondegenerate.body
      listRule4_nondegenerate.result := by
  intro env hc t hF
  have hbp : env "b" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [listRule4_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have heq : 2 * env "c" * env "d" + -1 * env "b" * env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [listRule4_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule4_nondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule4_nondegenerate.body ↔
      (q < 0 → env "a" + env "b" * w + env "c" * w ^ 2 ≠ 0) := by
    intro w
    simp [listRule4_nondegenerate, Defined, eval, hkp, Toolkit.integrationRec40_toInt?_two]
  have hDG : ∀ w, Defined I (Function.update env "x" w) listRule4_nondegenerate.result ↔
      (q + 1 < 0 → env "a" + env "b" * w + env "c" * w ^ 2 ≠ 0) := by
    intro w
    simp [listRule4_nondegenerate, Defined, eval, hkp1, Toolkit.integrationRec40_toInt?_neg_one, Toolkit.integrationRec40_toInt?_two, hbp]
  have hE : ∀ w, eval I (Function.update env "x" w) listRule4_nondegenerate.result =
      env "d" * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) *
        (env "b" * (env "p" + 1))⁻¹ := by
    intro w
    simp [listRule4_nondegenerate, eval, hkp1, Toolkit.integrationRec40_toInt?_neg_one, Toolkit.integrationRec40_toInt?_two]
  have hEF : eval I (Function.update env "x" t) listRule4_nondegenerate.body =
      (env "d" + env "e" * t) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
    simp [listRule4_nondegenerate, eval, hkp, Toolkit.integrationRec40_toInt?_two]
  have ht := (hD t).1 hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact (hDG w).2 fun h => (hD w).1 hw (by omega)
  · have hne : env "a" + env "b" * t + env "c" * t ^ 2 ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    rw [hEF, show (fun w => eval I (Function.update env "x" w) listRule4_nondegenerate.result) =
        fun w => env "d" * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) *
          (env "b" * (env "p" + 1))⁻¹ from funext hE]
    have hQ : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2)
        (env "b" * 1 + env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add
        (((hasDerivAt_id' t).pow 2).const_mul (env "c"))
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hne) hQ).const_mul
      (env "d")).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    rw [hp] at hbp ⊢
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = V
    have hb0 : env "b" ≠ 0 := left_ne_zero_of_mul hbp
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hbp]
    linear_combination (V * t * ((q : 𝕜) + 1)) * heq

theorem listRule4_nondegenerate_real : listRule4_nondegenerate.Holds .real :=
  rubi1212r4Nondeg_holds Interp.real

theorem listRule4_nondegenerate_complex : listRule4_nondegenerate.Holds .complex :=
  rubi1212r4Nondeg_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.2 #1 when d ≠ 0 and e ≠ 0 -/
def listRule1_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_2_r1_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 7401
  description := "RUBI 1.2.1.2 #1 when d ≠ 0 and e ≠ 0"
  provenance := S1_2_1.Helpers.integrationRec48_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:1" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.2 #1** with `d ≠ 0` and `e ≠ 0`: `a + b x + c x² = (d + e x) (a/d + c x/e)`. -/
theorem rubi1212r1Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule1_nondegenerate.conditions listRule1_nondegenerate.body listRule1_nondegenerate.result listRule1_nondegenerate.integrals := by
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [listRule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [listRule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h1 : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.integrationRec48_toInt?_two] using h
  have hdi : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd
  have hei : env "e" * (env "e")⁻¹ = 1 := mul_inv_cancel₀ he
  have hQ : ∀ w : 𝕜, (env "a" + env "b" * w + env "c" * w ^ 2) = (env "d" + env "e" * w) * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w) := fun w => by
    linear_combination (-w * (env "d")⁻¹ * (env "e")⁻¹) * h1 +
      (env "c" * env "d" * (env "e")⁻¹ * w - env "b" * w * env "e" * (env "e")⁻¹) * hdi +
      (env "a" * env "e" * (env "d")⁻¹ * w - env "b" * w) * hei - env "a" * hdi - env "c" * w ^ 2 * hei
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule1_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule1_nondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "m" + env "p") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule1_nondegenerate.body →
      (k < 0 → (env "d" + env "e" * w) ≠ 0) ∧ (q < 0 → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [listRule1_nondegenerate, Defined, eval, hkm, hkp, Toolkit.integrationRec48_toInt?_two] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1', h2'⟩ := hD w hw
    simp [Defined, eval, hkmp, hkp, Toolkit.integrationRec48_toInt?_neg_one, hd, he]
    refine ⟨fun hkq hD0 => ?_, fun hq hL => h2' hq (by rw [hQ w, hL, mul_zero])⟩
    by_cases hq : q < 0
    · exact h2' hq (by rw [hQ w, hD0, zero_mul])
    · exact h1' (by omega) hD0
  · exact Eventually.of_forall fun w => by simp [listRule1_nondegenerate, Defined, eval, recEnv]
  · simp only [listRule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule1_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule1_nondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [listRule1_nondegenerate, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [listRule1_nondegenerate, eval, hkm, hkp, hkmp, Toolkit.integrationRec48_toInt?_neg_one, Toolkit.integrationRec48_toInt?_two]
    have hz : env "d" + env "e" * t ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hD0 : env "d" + env "e" * t = 0
      · have hk : 0 ≤ k := by
          by_contra hk
          exact ht.1 (by omega) hD0
        have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2 (by omega) (by rw [hQ t, hD0, zero_mul])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hD0
    rw [hQ t, mul_zpow, zpow_add' hz]
    ring

theorem listRule1_nondegenerate_real : listRule1_nondegenerate.Holds .real :=
  rubi1212r1Nondeg_holds Interp.real

theorem listRule1_nondegenerate_complex : listRule1_nondegenerate.Holds .complex :=
  rubi1212r1Nondeg_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (d + e x) (a + c x^2)^p, when 2 c (p + 1) ≠ 0 -/
def listRule14_linearTimesQuadraticPowerNondegenerate : CRule where
  id := "integration.linear_times_quadratic_power_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.var "d") (.var "I1")))
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))]
  independent := ["a", "c", "d", "e", "p"]
  conditions := [.ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9114
  description := "∫ (d + e x) (a + c x^2)^p, when 2 c (p + 1) ≠ 0"
  provenance := S1.Helpers.integrationRec93_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:14" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#14"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem integrationRec93_linTrinomPowNondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule13_linearTimesTrinomialPowerNondegenerate.conditions listRule13_linearTimesTrinomialPowerNondegenerate.body listRule13_linearTimesTrinomialPowerNondegenerate.result listRule13_linearTimesTrinomialPowerNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [listRule13_linearTimesTrinomialPowerNondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec93_toInt?_two] at hN0
  have hN1 := hc (.ne (.var "p") (.int (-1))) (by simp [listRule13_linearTimesTrinomialPowerNondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec93_toInt?_two] at hN1
  have hN2 := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [listRule13_linearTimesTrinomialPowerNondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec93_toInt?_two] at hN2
  have hN3 := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [listRule13_linearTimesTrinomialPowerNondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec93_toInt?_two] at hN3
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule13_linearTimesTrinomialPowerNondegenerate, Defined, eval, hk_p] at h
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have e_p1 : I.toInt? (env "p" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule13_linearTimesTrinomialPowerNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [listRule13_linearTimesTrinomialPowerNondegenerate, Defined, eval, Toolkit.integrationRec93_toInt?_neg_one, Toolkit.integrationRec93_toInt?_two, hk_p, e_p1] at hw ⊢ <;>
    first | exact hw | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [listRule13_linearTimesTrinomialPowerNondegenerate, Defined, eval, recEnv, Toolkit.integrationRec93_toInt?_neg_one, Toolkit.integrationRec93_toInt?_two, hk_p, e_p1, hN0, hN1, hN2, hN3] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto | (trace_state; sorry)
  · simp only [listRule13_linearTimesTrinomialPowerNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hw := hF.self_of_nhds
    simp [listRule13_linearTimesTrinomialPowerNondegenerate, Defined, eval, Toolkit.integrationRec93_toInt?_neg_one, Toolkit.integrationRec93_toInt?_two, hk_p, e_p1] at hw
    have hQ0 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left; tauto
      · right; omega
    have hQ1 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hQ0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hQd : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2) (env "b" * 1 + env "c" * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (((hasDerivAt_id' t).const_mul _).const_add _).add ((hasDerivAt_pow 2 t).const_mul _)
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hQ1) hQd
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (recEnv env (listRule13_linearTimesTrinomialPowerNondegenerate.integrals.map (·.1)) Φ "x" w) listRule13_linearTimesTrinomialPowerNondegenerate.result) =
        fun w => (((env "e" * ((env "a" + (env "b" * w)) + (env "c" * w ^ 2)) ^ (k + 1)) * ((2 * env "c") * (env "p" + 1))⁻¹) + (((((2 * env "c") * env "d") + (((-1) * env "b") * env "e")) * (2 * env "c")⁻¹) * Φ "I1" w)) := by
      funext w
      simp [listRule13_linearTimesTrinomialPowerNondegenerate, eval, recEnv, Toolkit.integrationRec93_toInt?_neg_one, Toolkit.integrationRec93_toInt?_two, hk_p, e_p1, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine (((hQp.const_mul _).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    try rw [Toolkit.integrationRec93_zpow_succ_of _ _ hQ0]
    simp [listRule13_linearTimesTrinomialPowerNondegenerate, eval, Toolkit.integrationRec93_toInt?_neg_one, Toolkit.integrationRec93_toInt?_two, hk_p, e_p1]
    simp only [h_p] at *
    push_cast
    first | (field_simp; ring) | (trace_state; sorry)

theorem linearQuadPowNondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule14_linearTimesQuadraticPowerNondegenerate.conditions listRule14_linearTimesQuadraticPowerNondegenerate.body listRule14_linearTimesQuadraticPowerNondegenerate.result listRule14_linearTimesQuadraticPowerNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.var "p") (.int (-1))) (by simp [listRule14_linearTimesQuadraticPowerNondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec93_toInt?_two] at hN0
  have hN1 := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [listRule14_linearTimesQuadraticPowerNondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec93_toInt?_two] at hN1
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule14_linearTimesQuadraticPowerNondegenerate, Defined, eval, hk_p] at h
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have e_p1 : I.toInt? (env "p" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule14_linearTimesQuadraticPowerNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [listRule14_linearTimesQuadraticPowerNondegenerate, Defined, eval, Toolkit.integrationRec93_toInt?_neg_one, Toolkit.integrationRec93_toInt?_two, hk_p, e_p1] at hw ⊢ <;>
    first | exact hw | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [listRule14_linearTimesQuadraticPowerNondegenerate, Defined, eval, recEnv, Toolkit.integrationRec93_toInt?_neg_one, Toolkit.integrationRec93_toInt?_two, hk_p, e_p1, hN0, hN1] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto | (trace_state; sorry)
  · simp only [listRule14_linearTimesQuadraticPowerNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hw := hF.self_of_nhds
    simp [listRule14_linearTimesQuadraticPowerNondegenerate, Defined, eval, Toolkit.integrationRec93_toInt?_neg_one, Toolkit.integrationRec93_toInt?_two, hk_p, e_p1] at hw
    have hQ0 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left; tauto
      · right; omega
    have hQ1 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hQ0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hQd : HasDerivAt (fun w => env "a" + env "c" * w ^ 2) (env "c" * ((2 : ℕ) * t ^ (2 - 1))) t :=
      ((hasDerivAt_pow 2 t).const_mul _).const_add _
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hQ1) hQd
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (recEnv env (listRule14_linearTimesQuadraticPowerNondegenerate.integrals.map (·.1)) Φ "x" w) listRule14_linearTimesQuadraticPowerNondegenerate.result) =
        fun w => (((env "e" * (env "a" + (env "c" * w ^ 2)) ^ (k + 1)) * ((2 * env "c") * (env "p" + 1))⁻¹) + (env "d" * Φ "I1" w)) := by
      funext w
      simp [listRule14_linearTimesQuadraticPowerNondegenerate, eval, recEnv, Toolkit.integrationRec93_toInt?_neg_one, Toolkit.integrationRec93_toInt?_two, hk_p, e_p1, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine (((hQp.const_mul _).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    try rw [Toolkit.integrationRec93_zpow_succ_of _ _ hQ0]
    simp [listRule14_linearTimesQuadraticPowerNondegenerate, eval, Toolkit.integrationRec93_toInt?_neg_one, Toolkit.integrationRec93_toInt?_two, hk_p, e_p1]
    simp only [h_p] at *
    push_cast
    first | (field_simp; ring) | (trace_state; sorry)

theorem listRule13_linearTimesTrinomialPowerNondegenerate_real : listRule13_linearTimesTrinomialPowerNondegenerate.Holds .real := integrationRec93_linTrinomPowNondeg_holds Interp.real

theorem listRule13_linearTimesTrinomialPowerNondegenerate_complex : listRule13_linearTimesTrinomialPowerNondegenerate.Holds .complex := integrationRec93_linTrinomPowNondeg_holds Interp.complex

theorem listRule14_linearTimesQuadraticPowerNondegenerate_real : listRule14_linearTimesQuadraticPowerNondegenerate.Holds .real := linearQuadPowNondeg_holds Interp.real

theorem listRule14_linearTimesQuadraticPowerNondegenerate_complex : listRule14_linearTimesQuadraticPowerNondegenerate.Holds .complex := linearQuadPowNondeg_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi_1_2_1_2_r5 with NeQ[d, 0]; NeQ[e, 0] -/
def listRule5_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_2_r5_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))) (.var "p")))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0), .int (.var "p"), .gt (.var "p") (.int 0), .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 9171
  description := "rubi_1_2_1_2_r5 with NeQ[d, 0]; NeQ[e, 0]"
  provenance := S1_2.Helpers.migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:5" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#5"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi1212r5Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule5_nondegenerate.conditions listRule5_nondegenerate.body listRule5_nondegenerate.result listRule5_nondegenerate.integrals := by
  intro env hc t hF
  have heq : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule5_nondegenerate])
    simp [Cond.Holds, Defined, eval, Toolkit.integrationRec99_toInt?_two] at h
    linear_combination h
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [listRule5_nondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [listRule5_nondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "p") (.int 0)) (by simp [listRule5_nondegenerate])
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule5_nondegenerate, Defined, eval, hk_p] at h
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hk : 0 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [h_p] at hg
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "p" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k + 1 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule5_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact Eventually.of_forall fun w => by
      simp [Defined, eval, hk_p, e1, Toolkit.integrationRec99_toInt?_neg_one, hd, he, hk0, hk1]
  · exact Eventually.of_forall fun w => by simp [listRule5_nondegenerate, Defined]
  · simp only [listRule5_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule5_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule5_nondegenerate.result) = Φ "I1" := by
      funext w; simp [listRule5_nondegenerate, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have hQ : (env "a" + env "b" * t + env "c" * t ^ 2) = (env "d" + env "e" * t) * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t) := by
      field_simp
      first | linear_combination (-t) * heq | linear_combination t * heq | linear_combination (-t * env "d" * env "e") * heq | linear_combination (t * env "d" * env "e") * heq
    have key : (env "d" + env "e" * t) ^ (k + 1) * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t) ^ k = (env "d" + env "e" * t) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ k := by
      rw [hQ, mul_zpow, Toolkit.integrationRec99_zpow_succ_of _ _ (Or.inr (by omega))]
      ring
    simpa [listRule5_nondegenerate, eval, hk_p, e1, Toolkit.integrationRec99_toInt?_neg_one, Toolkit.integrationRec99_toInt?_two] using key

theorem listRule5_nondegenerate_real : listRule5_nondegenerate.Holds .real :=
  rubi1212r5Nondeg_holds Interp.real Interp.real_lt_rat

theorem listRule5_nondegenerate_complex : listRule5_nondegenerate.Holds .complex :=
  rubi1212r5Nondeg_holds Interp.complex Interp.complex_lt_rat

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.1.2 #87 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule87_fractional_counterexample_real : ¬rule87.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    rule87 h (by simp [rule87, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [rule87])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule87, h0, h0.ne', pow_pos h0 2])
  real_defined [rule87] at hΦ

/-- 1.2.1.2 #86 fails over `ℝ` at `b = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule86_fractional_counterexample_real : ¬rule86.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    rule86 h (by simp [rule86, List.lookup])
    (fun s => if s = "b" then 0 else if s = "m" then -2 else 1)
    (by real_defined [rule86])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule86, h0, h0.ne', pow_pos h0 2])
  real_defined [rule86] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 1.2.1.2 #15 fails over `ℝ` at `b = 0` and `c = 0` and `m = 0`, `p = -3 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem listRule15_fractional_counterexample_real : ¬listRule15.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    listRule15 h (by simp [listRule15, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "m" then 0 else if s = "p" then
      -3 / 2 else 1)
    (by real_defined [listRule15, S1.section1StatedCounterexamplesE_halves, S1.section1StatedCounterexamplesE_rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule15, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesE_halves, S1.section1StatedCounterexamplesE_rats])
  real_defined [listRule15, S1.section1StatedCounterexamplesE_halves, S1.section1StatedCounterexamplesE_rats] at hΦ

/-- 1.2.1.2 #16 fails over `ℝ` at `b = 0` and `c = 0`, `p = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule16_fractional_counterexample_real : ¬listRule16.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    listRule16 h (by simp [listRule16, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "p" then 3 / 2 else 1)
    (by real_defined [listRule16, S1.section1StatedCounterexamplesE_halves, S1.section1StatedCounterexamplesE_rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule16, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesE_halves, S1.section1StatedCounterexamplesE_rats])
  real_defined [listRule16, S1.section1StatedCounterexamplesE_halves, S1.section1StatedCounterexamplesE_rats] at hΦ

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

/-- 1.2.1.2 #10 fails over `ℝ` at `a = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule10_fractional_counterexample_real : ¬listRule10.HoldsF .real := by
  intro h
  have hΦ := plain_defined listRule10 h
    (fun s => if s = "a" then 0 else 1)
    (by real_defined [listRule10, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats, S1.thirds, S1.defs_more, S1.more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule10, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats,
        S1.thirds, S1.defs_more, S1.more_vals])
  real_defined [listRule10, substAtF, List.lookup, S1.section1StatedCounterexamplesH_root_one, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats,
    S1.thirds, S1.defs_more, S1.more_vals] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #4: a linear factor proportional to the derivative of the quadratic. -/
theorem rubi1212r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" listRule4_nondegenerate.conditions
      listRule4_nondegenerate.body listRule4_nondegenerate.result := by
  intro env hcs t hQ
  simp [listRule4_nondegenerate, CondF, DefinedF, evalF] at hcs hQ ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, hb, hp⟩ := hcs
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := (hasDerivAt_next K (f := fun v => a + b * v + c * v ^ 2) hQ.self_of_nhds
    (hasDerivAt_trinomial a b c t)).const_mul
    (d * (b * (p + 1))⁻¹)
  convert h using 1
  · funext v; ring
  have hk := mul_inv_cancel₀ (mul_ne_zero hb hp)
  generalize (b * (p + 1))⁻¹ = k at hk ⊢
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  clear * - hk h0
  grind

theorem listRule4_nondegenerate_fractional_real : listRule4_nondegenerate.HoldsF .real :=
  rubi1212r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule4_nondegenerate_fractional_complex : listRule4_nondegenerate.HoldsF .complex :=
  rubi1212r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #14: a linear factor times a power of a binomial quadratic. -/
theorem linearQuadPowNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule14_linearTimesQuadraticPowerNondegenerate.conditions
      listRule14_linearTimesQuadraticPowerNondegenerate.body listRule14_linearTimesQuadraticPowerNondegenerate.result
      listRule14_linearTimesQuadraticPowerNondegenerate.integrals := by
  intro env hcs t hQ
  simp [listRule14_linearTimesQuadraticPowerNondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hQ ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hc, hp⟩ := hcs
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨hQ, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_next K (f := fun v => a + c * v ^ 2) hQ.self_of_nhds
    (hasDerivAt_binomial a c t)).const_mul
    (e * (2 * c * (p + 1))⁻¹)).add (hΦ.const_mul d)
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  have hk := mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hc) hp)
  generalize (2 * c * (p + 1))⁻¹ = k at hk ⊢
  generalize P.pow (a + c * t ^ 2) p = W
  clear * - hk
  grind

theorem listRule14_linearTimesQuadraticPowerNondegenerate_fractional_real :
    listRule14_linearTimesQuadraticPowerNondegenerate.HoldsF .real :=
  linearQuadPowNondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule14_linearTimesQuadraticPowerNondegenerate_fractional_complex :
    listRule14_linearTimesQuadraticPowerNondegenerate.HoldsF .complex :=
  linearQuadPowNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #11: raising the exponent of the quadratic under a linear factor. -/
theorem linQuadPowReduce_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" listRule11.conditions
      listRule11.body listRule11.result
      listRule11.integrals := by
  intro env hcs t hQ
  simp [listRule11, CondF, DefinedF, evalF, recEnv] at hcs hQ ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hd, h3, -⟩ := hcs
  have hp : p + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨hQ1, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_next K (f := fun v => a + b * v + c * v ^ 2) hQ.self_of_nhds
    (hasDerivAt_trinomial a b c t)).mul
    (hasDerivAt_line (b * d + -(2 * a * e)) (2 * c * d + -(b * e)) t)).const_mul
      ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹).add
    (hΦ.const_mul ((-3 + -(2 * p)) * (2 * c * d + -(b * e)) *
      ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p (K.ne_zero _ _ hQ.self_of_nhds)]
  have hk := mul_inv_cancel₀ (mul_ne_zero hp hd)
  generalize ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k at hk ⊢
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  clear * - hk
  grind

theorem listRule11_fractional_real : listRule11.HoldsF .real :=
  linQuadPowReduce_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem listRule11_fractional_complex :
    listRule11.HoldsF .complex :=
  linQuadPowReduce_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

omit [CharZero 𝕜] in
/-- #1 (4.16.1): the quadratic factors as `(d + e x) (a / d + c x / e)`. -/
theorem rubi1212r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule1_nondegenerate.conditions
      listRule1_nondegenerate.body listRule1_nondegenerate.result
      listRule1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, hp, hd, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  replace hp := eq_intCast hp
  have hfac : ∀ x : 𝕜, a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
    intro x
    field_simp
    linear_combination (-x) * h0
  have hDp : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + p) := by
    obtain ⟨n, rfl⟩ := hp
    exact hD.mono fun x hx => K.defined_add_int n hx
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * x) p := by
    obtain ⟨n, rfl⟩ := hp
    exact hQ.mono fun x hx =>
      K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  rwa [pow_split K hp (K.ne_zero _ _ hD.self_of_nhds) (hfac t)] at hΦ

theorem listRule1_nondegenerate_fractional_real : listRule1_nondegenerate.HoldsF .real :=
  rubi1212r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule1_nondegenerate_fractional_complex :
    listRule1_nondegenerate.HoldsF .complex :=
  rubi1212r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #2 (4.16.1): the binomial factors as `(d + e x) (a / d + c x / e)`.  At a non-integer `p`
the conditions `0 < a` and `0 < d` let the power distribute over the factors. -/
theorem rubi1212r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (S : SplitsPower I P) :
    AntiderivRecHoldsF I P "x" listRule2_nondegenerate.conditions
      listRule2_nondegenerate.body listRule2_nondegenerate.result
      listRule2_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule2_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, h1, h2, -, hd, he⟩ := hcs
  have key : ∀ x : 𝕜, P.powDefined (d + e * x) m → P.powDefined (a + c * x ^ 2) p →
      P.powDefined (d + e * x) (m + p) ∧ P.powDefined (a * d⁻¹ + c * e⁻¹ * x) p ∧
        P.pow (d + e * x) (m + p) * P.pow (a * d⁻¹ + c * e⁻¹ * x) p =
          P.pow (d + e * x) m * P.pow (a + c * x ^ 2) p := by
    intro x hD hQ
    have hf := binomial_factor h0 hd he x
    by_cases hp : ∃ n : ℤ, p = n
    · have hs := pow_split K (m := m) hp (K.ne_zero _ _ hD) hf
      obtain ⟨n, rfl⟩ := hp
      exact ⟨K.defined_add_int n hD,
        K.int_defined _ n (right_ne_zero_of_mul (hf ▸ K.ne_zero _ _ hQ)), hs⟩
    · have hn : ¬ ∃ n, I.toInt? p = some n := fun h => hp (eq_intCast h)
      exact S a c d e m p x h0 (h1.resolve_left hn) (h2.resolve_left hn) he hp hD hQ
  have hb := hF.1.and hF.2
  have hDp := hb.mono fun x hx => (key x hx.1 hx.2).1
  have hY := hb.mono fun x hx => (key x hx.1 hx.2).2.1
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  rwa [(key t hF.1.self_of_nhds hF.2.self_of_nhds).2.2] at hΦ

theorem listRule2_nondegenerate_fractional_real : listRule2_nondegenerate.HoldsF .real :=
  rubi1212r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real splitsPower_real

theorem listRule2_nondegenerate_fractional_complex : listRule2_nondegenerate.HoldsF .complex :=
  rubi1212r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex splitsPower_complex

omit [CharZero 𝕜] in
theorem rubi1212r6_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" listRule6.conditions listRule6.body listRule6.result
      listRule6.integrals := by
  intro env _ t hF
  simp [listRule6, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem listRule6_fractional_real : listRule6.HoldsF .real :=
  rubi1212r6_holdsF Interp.real PowerExt.real

theorem listRule6_fractional_complex : listRule6.HoldsF .complex :=
  rubi1212r6_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
theorem rubi1212r6_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule6.conditions listRule6.body listRule6.result
      listRule6.integrals := by
  intro env _ t hF
  simp [listRule6, Defined, eval, recEnv] at hF ⊢
  exact hF

theorem listRule6_real : listRule6.Holds .real :=
  rubi1212r6_holds Interp.real

theorem listRule6_complex : listRule6.Holds .complex :=
  rubi1212r6_holds Interp.complex

omit [CharZero 𝕜] in
theorem rubi1212r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule8.conditions listRule8.body listRule8.result
      listRule8.integrals := by
  intro env _ t hF
  simp [listRule8, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  refine ⟨hF, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul d).add (h2.const_mul e) using 1
  ring

theorem listRule8_fractional_real : listRule8.HoldsF .real :=
  rubi1212r8_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule8_fractional_complex : listRule8.HoldsF .complex :=
  rubi1212r8_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `listRule7` with the condition `c ≠ 0`. -/
def listRule7_nondegenerate : CRule :=
  { listRule7 with
    id := listRule7.id ++ "_nondegenerate"
    conditions := listRule7.conditions ++ [.ne (.var "c") (.int 0)] }

theorem rubi1212r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule7_nondegenerate.conditions listRule7_nondegenerate.body
      listRule7_nondegenerate.result
      listRule7_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule7_nondegenerate, listRule7, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hc⟩ := hcs
  refine ⟨hF, fun Φ h1 h2 => ⟨Or.inl hc, ?_⟩⟩
  convert (h1.const_mul ((2 * c * d + -(b * e)) * (2 * c)⁻¹)).add
    (h2.const_mul (e * (2 * c)⁻¹)) using 1
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi
  field_simp
  ring

theorem listRule7_nondegenerate_fractional_real : listRule7_nondegenerate.HoldsF .real :=
  rubi1212r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule7_nondegenerate_fractional_complex : listRule7_nondegenerate.HoldsF .complex :=
  rubi1212r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

theorem rubi1212r9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (R : Toolkit.RootPower I P) :
    AntiderivHoldsUnderF I P "x" listRule9.conditions listRule9.body listRule9.result := by
  intro env hcs t hF
  simp [listRule9, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hd⟩ := hcs
  have hR := hF.1.mono fun v hv => R _ hv
  refine ⟨⟨hR.mono fun v hv => hv.2.1, hR.mono fun v hv =>
    Or.inl ⟨hd, hv.2.2.2 _ ▸ hv.2.2.1⟩⟩, ?_⟩
  have h := (Toolkit.hasDerivAt_over_root K R (f := fun v => a + b * v + c * v ^ 2)
    (r := b * d + -(2 * a * e)) (s := 2 * c * d + -(b * e)) (k := b ^ 2 + -(4 * a * c))
    hF.1.self_of_nhds (hasDerivAt_trinomial a b c t)).const_mul (-2)
  convert h using 1
  · funext v; ring
  generalize (P.pow (a + b * t + c * t ^ 2) (3 * 2⁻¹))⁻¹ = W
  have hk := mul_inv_cancel₀ hd
  generalize (b ^ 2 + -(4 * a * c))⁻¹ = k at hk ⊢
  linear_combination (-((d + e * t) * W)) * hk

theorem listRule9_fractional_real : listRule9.HoldsF .real :=
  rubi1212r9_holdsF Interp.real PowerExt.real PowerCalc.real rootPower_real

theorem listRule9_fractional_complex : listRule9.HoldsF .complex :=
  rubi1212r9_holdsF Interp.complex PowerExt.complex PowerCalc.complex rootPower_complex

/-- `listRule10` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def listRule10_nondegenerate : CRule :=
  { listRule10 with
    id := listRule10.id ++ "_nondegenerate"
    conditions := listRule10.conditions ++ [.ne (.var "a") (.int 0), .ne (.var "c") (.int 0)] }

theorem rubi1212r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (R : Toolkit.RootPower I P) :
    AntiderivHoldsUnderF I P "x" listRule10_nondegenerate.conditions listRule10_nondegenerate.body
      listRule10_nondegenerate.result := by
  intro env hcs t hF
  simp [listRule10_nondegenerate, listRule10, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨ha, hc⟩ := hcs
  have hR := hF.1.mono fun v hv => R _ hv
  refine ⟨⟨hR.mono fun v hv => hv.2.1, hR.mono fun v hv =>
    Or.inl ⟨⟨ha, hc⟩, hv.2.2.2 _ ▸ hv.2.2.1⟩⟩, ?_⟩
  have h := Toolkit.hasDerivAt_over_root K R (f := fun v => a + c * v ^ 2)
    (r := -(a * e)) (s := c * d) (k := a * c)
    hF.1.self_of_nhds (hasDerivAt_binomial a c t)
  convert h using 1
  generalize (P.pow (a + c * t ^ 2) (3 * 2⁻¹))⁻¹ = W
  have hk := mul_inv_cancel₀ (mul_ne_zero ha hc)
  generalize (a * c)⁻¹ = k at hk ⊢
  linear_combination (-((d + e * t) * W)) * hk

theorem listRule10_nondegenerate_fractional_real : listRule10_nondegenerate.HoldsF .real :=
  rubi1212r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real rootPower_real

theorem listRule10_nondegenerate_fractional_complex : listRule10_nondegenerate.HoldsF .complex :=
  rubi1212r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex rootPower_complex

/-- `listRule15` with the condition `c ≠ 0`. -/
def listRule15_nondegenerate : CRule :=
  { listRule15 with
    id := listRule15.id ++ "_nondegenerate"
    conditions := listRule15.conditions ++ [.ne (.var "c") (.int 0)] }

theorem rubi1212r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule15_nondegenerate.conditions listRule15_nondegenerate.body
      listRule15_nondegenerate.result
      listRule15_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule15_nondegenerate, listRule15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, h1, hm, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, hn⟩ := eq_intCast hm
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  obtain rfl : m = ((2 * n : ℤ) : 𝕜) := by
    push_cast
    field_simp at hn
    linear_combination hn
  rw [hn]
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hQn := K.ne_zero _ _ hQ.self_of_nhds
  have he : e ≠ 0 := by
    rintro rfl
    have : d = 0 := by simpa [hc] using h1
    simp [this] at hD0
  have hcn : P.pow c (n : 𝕜) ≠ 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  refine ⟨hQ.mono fun x hx => K.defined_add_int _ hx, fun Φ hΦ =>
    ⟨⟨K.int_defined _ _ he, K.int_defined _ _ hc, Or.inl hcn⟩, ?_⟩⟩
  convert hΦ.const_mul (P.pow e ((2 * n : ℤ) : 𝕜) * (P.pow c (n : 𝕜))⁻¹) using 1
  have hs := congrArg (· ^ n) (Toolkit.square_relation (by norm_num) hc h0 h1 t)
  have hsq : ∀ u : 𝕜, (u ^ 2) ^ n = u ^ (2 * n) := fun u => by
    rw [← zpow_natCast, ← zpow_mul]; norm_cast
  simp only [mul_zpow, hsq] at hs
  rw [K.pow_add_int _ _ _ hQn]
  simp only [K.pow_int] at hcn ⊢
  have hk := mul_inv_cancel₀ hcn
  generalize (c ^ n)⁻¹ = k at hk ⊢
  linear_combination P.pow (a + b * t + c * t ^ 2) p * k * hs -
    P.pow (a + b * t + c * t ^ 2) p * (d + e * t) ^ (2 * n) * hk

theorem listRule15_nondegenerate_fractional_real : listRule15_nondegenerate.HoldsF .real :=
  rubi1212r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule15_nondegenerate_fractional_complex : listRule15_nondegenerate.HoldsF .complex :=
  rubi1212r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `listRule16` with the condition `c ≠ 0`. -/
def listRule16_nondegenerate : CRule :=
  { listRule16 with
    id := listRule16.id ++ "_nondegenerate"
    conditions := listRule16.conditions ++ [.ne (.var "c") (.int 0)] }

theorem rubi1212r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule16_nondegenerate.conditions listRule16_nondegenerate.body
      listRule16_nondegenerate.result
      listRule16_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule16_nondegenerate, listRule16, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, h1, hm, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, hn⟩ := eq_intCast hm
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  obtain ⟨k, rfl, hk⟩ : ∃ k : 𝕜, m = k + 1 ∧ k = ((2 * n : ℤ) : 𝕜) := by
    refine ⟨m + -1, by ring, ?_⟩
    push_cast
    field_simp at hn
    linear_combination hn
  simp only [add_neg_cancel_right] at hn ⊢
  rw [hn]; subst hk
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hQn := K.ne_zero _ _ hQ.self_of_nhds
  have he : e ≠ 0 := by
    rintro rfl
    have : d = 0 := by simpa [hc] using h1
    simp [this] at hD0
  have hcn : P.pow c (n : 𝕜) ≠ 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  refine ⟨hQ.mono fun x hx => K.defined_add_int _ hx, fun Φ hΦ =>
    ⟨⟨K.int_defined _ _ he, K.int_defined _ _ hc, Or.inl hcn⟩, ?_⟩⟩
  convert hΦ.const_mul (P.pow e ((2 * n : ℤ) : 𝕜) * (P.pow c (n : 𝕜))⁻¹) using 1
  have hs := congrArg (· ^ n) (Toolkit.square_relation (by norm_num) hc h0 h1 t)
  have hsq : ∀ u : 𝕜, (u ^ 2) ^ n = u ^ (2 * n) := fun u => by
    rw [← zpow_natCast, ← zpow_mul]; norm_cast
  simp only [mul_zpow, hsq] at hs
  rw [K.pow_add_int _ _ _ hQn, K.pow_add_one _ hD0]
  simp only [K.pow_int] at hcn ⊢
  have hk := mul_inv_cancel₀ hcn
  generalize (c ^ n)⁻¹ = k at hk ⊢
  linear_combination (d + e * t) * P.pow (a + b * t + c * t ^ 2) p * k * hs -
    (d + e * t) * P.pow (a + b * t + c * t ^ 2) p * (d + e * t) ^ (2 * n) * hk

theorem listRule16_nondegenerate_fractional_real : listRule16_nondegenerate.HoldsF .real :=
  rubi1212r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule16_nondegenerate_fractional_complex : listRule16_nondegenerate.HoldsF .complex :=
  rubi1212r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

theorem freeExponent_real : Toolkit.FreeExponent Interp.real PowerExt.real := by
  rintro u m q hm (hu | ⟨-, n, hn⟩)
  · exact ⟨Or.inl hu, (Real.rpow_pos_of_pos hu _).ne', Real.rpow_add hu _ _⟩
  · exact absurd ((Interp.real.toInt?_eq _ _).2 hn) (hm n)

theorem freeExponent_complex : Toolkit.FreeExponent Interp.complex PowerExt.complex := by
  rintro u m q hm (hu | ⟨-, n, hn⟩)
  · have h0 := Complex.slitPlane_ne_zero hu
    exact ⟨Or.inl hu, by simp [PowerExt.complex, Complex.cpow_eq_zero_iff, h0],
      Complex.cpow_add _ _ h0⟩
  · exact absurd ((Interp.complex.toInt?_eq _ _).2 hn) (hm n)

/-- `listRule17` with the condition `c ≠ 0`. -/
def listRule17_nondegenerate : CRule :=
  { listRule17 with
    id := listRule17.id ++ "_nondegenerate"
    conditions := listRule17.conditions ++ [.ne (.var "c") (.int 0)] }

theorem rubi1212r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (E : Toolkit.FreeExponent I P) :
    AntiderivRecHoldsF I P "x" listRule17_nondegenerate.conditions listRule17_nondegenerate.body
      listRule17_nondegenerate.result
      listRule17_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule17_nondegenerate, listRule17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, h1, hm, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hE := hD.mono fun v hv => E _ _ (2 * p) hm hv
  have hmp : ∀ᶠ v in 𝓝 t, P.powDefined (d + e * v) (m + 2 * p) :=
    hD.mono fun v hv => (E _ _ (m + 2 * p) hm hv).1
  refine ⟨hmp, fun Φ hΦ => ⟨⟨hQ, hE.mono fun v hv => hv.1, hE.mono fun v hv => Or.inl hv.2.1⟩, ?_⟩⟩
  obtain ⟨hE1, hE2, hE3⟩ := hE.self_of_nhds
  have hDn := K.ne_zero _ _ hD.self_of_nhds
  have hQn := K.ne_zero _ _ hQ.self_of_nhds
  have hrel : (b + 2 * c * t) * (d + e * t) = 2 * e * (a + b * t + c * t ^ 2) := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hc)
    linear_combination (b + 2 * c * t) * h1 + e * h0
  have h := ((K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hQ.self_of_nhds
    (hasDerivAt_trinomial a b c t)).mul ((K.hasDerivAt_affine hE1).inv hE2)).mul hΦ
  convert h using 1
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [hE3]
  generalize P.pow (d + e * t) (2 * p) = V at hE2 ⊢
  generalize P.pow (d + e * t) m = U
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  have hz : p * W * (b + 2 * c * t) / (a + b * t + c * t ^ 2) * V⁻¹ +
      W * (-(2 * p * e * V / (d + e * t)) / V ^ 2) = 0 := by
    have hVi := mul_inv_cancel₀ hE2
    have hDi := mul_inv_cancel₀ hDn
    have hQi := mul_inv_cancel₀ hQn
    simp only [div_eq_mul_inv, sq, mul_inv]
    generalize V⁻¹ = Vi at hVi ⊢
    generalize (d + e * t)⁻¹ = Di at hDi ⊢
    generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
    clear * - hVi hDi hQi hrel
    grind
  rw [hz]
  field_simp
  ring

theorem listRule17_nondegenerate_fractional_real : listRule17_nondegenerate.HoldsF .real :=
  rubi1212r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real freeExponent_real

theorem listRule17_nondegenerate_fractional_complex : listRule17_nondegenerate.HoldsF .complex :=
  rubi1212r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex freeExponent_complex

omit [CharZero 𝕜] in
/-- The same with two residuals. -/
theorem undefinedResult₂ (I : Interp 𝕜) (F G H J : Expr) (cs : List Cond)
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ cs, c.Holds I env)
    (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F)
    (hG : ∀ Φ, ¬ Defined I (recEnv env ["I1", "I2"] Φ "x" t) G) :
    ¬ AntiderivRecHolds I "x" cs F G [("I1", H), ("I2", J)] := by
  let k := eval I (Function.update env "x" t) H
  let l := eval I (Function.update env "x" t) J
  apply not_antiderivRecHolds_result (ints := [("I1", H), ("I2", J)]) env t hcs hF
    (fun s z => (if s = "I1" then k else l) * z) _ (hG _)
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · simpa [k] using (hasDerivAt_id' t).const_mul k
  · simpa [l] using (hasDerivAt_id' t).const_mul l

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem listRule7_counterexample_real : ¬ listRule7.Holds .real := by
  have i0 : Interp.real.toInt? 0 = some 0 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.real.toInt? 1 = some 1 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.real.toInt? (-1) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by simp)
  apply undefinedResult₂ Interp.real _ _ _ _ _
    (fun s => if s = "d" then 1 else if s = "e" then 1 else if s = "a" then 1 else if s = "b" then
      1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℝ) = q := ⟨0, by simp⟩
    norm_num [listRule7, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, real_lt]
  · filter_upwards [(continuous_id.tendsto 0).eventually_ne (show (0 : ℝ) ≠ -1 by norm_num)]
      with v hv
    have hv' : 1 + v ≠ 0 := fun h => hv (eq_neg_of_add_eq_zero_right h)
    simp [listRule7, Defined, eval, im, hv']
  · intro Φ
    simp [listRule7, Defined, eval, recEnv, im]

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem listRule7_counterexample_complex : ¬ listRule7.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.complex.toInt? 2 = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult₂ Interp.complex _ _ _ _ _
    (fun s => if s = "d" then 1 else if s = "e" then 1 else if s = "a" then 1 else if s = "b" then
      1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℂ) = q := ⟨0, by simp⟩
    norm_num [listRule7, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, complex_lt]
  · filter_upwards [(continuous_id.tendsto 0).eventually_ne (show (0 : ℂ) ≠ -1 by norm_num)]
      with v hv
    have hv' : 1 + v ≠ 0 := fun h => hv (eq_neg_of_add_eq_zero_right h)
    simp [listRule7, Defined, eval, im, hv']
  · intro Φ
    simp [listRule7, Defined, eval, recEnv, im]

end

end OSR.Rubi.S1_2_1_2
