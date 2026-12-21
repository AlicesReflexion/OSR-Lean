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
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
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
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_3_3.Lemmas
public import OSR.Rubi.C1.S1_1_3_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.AffineTransfer
public import OSR.Toolkit.IntegrationRec29
public import OSR.Toolkit.IntegrationRec49
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section1StatedLinear
public import OSR.Toolkit.Section1StatedRewrites
public import OSR.Toolkit.Statements.AffineTransfer
public import OSR.Toolkit.Statements.BinomialSplit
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

/-! # Rubi section 1.1.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_3

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_1_1_3_3_r15 with NeQ[Multiply[b, Add[Multiply[n, Add[p, 1]], 1]], 0] (numerically checked) -/
def listRule15_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_3_r15_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0)]
  priority := 9006
  description := "rubi_1_1_3_3_r15 with NeQ[Multiply[b, Add[Multiply[n, Add[p, 1]], 1]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:15" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#15"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi_1_1_3_3_r15_nondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerCalc`. -/
theorem binomial_rubi1133r15Nondeg_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) (K : FractionalPower.PowerCalc I P) :
    FractionalPower.AntiderivRecHoldsF I P "x" listRule15_nondegenerate.conditions listRule15_nondegenerate.body
      listRule15_nondegenerate.result listRule15_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule15_nondegenerate, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨-, -, hb, hN⟩ := hcs
  obtain ⟨⟨hX, hA⟩, -⟩ := hF
  refine ⟨⟨hX, hA⟩, fun Φ h1 => ⟨⟨⟨hX, hA.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨hb, hN⟩⟩, ?_⟩⟩
  have hX0 := hX.self_of_nhds; have hA0 := hA.self_of_nhds
  have hTn := K.ne_zero _ _ hX0; have hAn := K.ne_zero _ _ hA0
  have hi := K.mul_pow_neg_one (mul_ne_zero hb hN)
  have hB := K.hasDerivAt_binomial1 hX0 (K.defined_add_one hA0)
  convert ((((hasDerivAt_id' t).const_mul d).mul hB).mul_const (P.pow (b * (n * (p + 1) + 1)) (-1))).add
    (h1.const_mul ((b * c * (n * (p + 1) + 1) + -(a * d)) * P.pow (b * (n * (p + 1) + 1)) (-1))) using 1
  generalize P.pow (b * (n * (p + 1) + 1)) (-1) = D at hi ⊢
  simp only [add_sub_cancel_right]
  rw [K.pow_add_one p hAn]
  generalize P.pow (a + b * P.pow t n) p = X
  rw [K.pow_eq_sub_one_mul n hTn]
  generalize P.pow t (n - 1) = Y
  linear_combination (-(X * (c + d * (Y * t)))) * hi

theorem listRule15_nondegenerate_fractional_real : listRule15_nondegenerate.HoldsF .real :=
  binomial_rubi1133r15Nondeg_holds Interp.real FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

theorem listRule15_nondegenerate_fractional_complex : listRule15_nondegenerate.HoldsF .complex :=
  binomial_rubi1133r15Nondeg_holds Interp.complex FractionalPower.PowerExt.complex FractionalPower.PowerCalc.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: with b = 3, c = 2 (other metavariables 0) the conditions hold and the integrand is defined near x = 1.0, but the result is not defined at x = 1.0 (Lean theorem OSR.Lp53RefR2.r117_counterexample_real). -/
theorem rule38_counterexample_real : ¬ rule38.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule38.conditions rule38.body rule38.result rule38.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (3 : ℝ) else if s = "c" then (2 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule38, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule38, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule38.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" then (3 : ℝ) else if s = "c" then (2 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule38, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule38, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule38, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp60Cx16.rubi1133r27_counterexample_complex). -/
theorem rule38_listRule27_counterexample_complex : ¬ rule38_listRule27.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule38_listRule27.conditions rule38_listRule27.body rule38_listRule27.result rule38_listRule27.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (3 : ℂ) else if s = "c" then (2 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "b" then (3 : ℂ) else if s = "c" then (2 : ℂ) else 0) (1 : ℂ) rule38_listRule27.body (by simp [rule38_listRule27, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp60Cx16_cx_sqrt_eq_zero, S1.lp60Cx16_cx_sqrt_one, S1.lp60Cx16_cx_sqrt_2, S1.lp60Cx16_cx_sqrt_inv_2, S1.lp60Cx16_cx_sqrt_3, S1.lp60Cx16_cx_sqrt_inv_3, S1.lp60Cx16_cx_sqrt_4, S1.lp60Cx16_cx_sqrt_inv_4, S1.lp60Cx16_cx_sqrt_5, S1.lp60Cx16_cx_sqrt_inv_5, S1.lp60Cx16_cx_sqrt_6, S1.lp60Cx16_cx_sqrt_inv_6, S1.lp60Cx16_cx_sqrt_7, S1.lp60Cx16_cx_sqrt_inv_7, S1.lp60Cx16_cx_sqrt_8, S1.lp60Cx16_cx_sqrt_inv_8, S1.lp60Cx16_cx_sqrt_9, S1.lp60Cx16_cx_sqrt_inv_9, S1.lp60Cx16_cx_sqrt_10, S1.lp60Cx16_cx_sqrt_inv_10, S1.lp60Cx16_cx_sqrt_11, S1.lp60Cx16_cx_sqrt_inv_11, S1.lp60Cx16_cx_sqrt_12, S1.lp60Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp60Cx16_cx_sqrt_eq_zero, S1.lp60Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp60Cx16_cx_sqrt_2, S1.lp60Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp60Cx16_cx_sqrt_3, S1.lp60Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp60Cx16_cx_sqrt_4, S1.lp60Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp60Cx16_cx_sqrt_5, S1.lp60Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp60Cx16_cx_sqrt_6, S1.lp60Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp60Cx16_cx_sqrt_7, S1.lp60Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp60Cx16_cx_sqrt_8, S1.lp60Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp60Cx16_cx_sqrt_9, S1.lp60Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp60Cx16_cx_sqrt_10, S1.lp60Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp60Cx16_cx_sqrt_11, S1.lp60Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp60Cx16_cx_sqrt_12, S1.lp60Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule38_listRule27, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp60Cx16_cx_sqrt_eq_zero, S1.lp60Cx16_cx_sqrt_one, S1.lp60Cx16_cx_sqrt_2, S1.lp60Cx16_cx_sqrt_inv_2, S1.lp60Cx16_cx_sqrt_3, S1.lp60Cx16_cx_sqrt_inv_3, S1.lp60Cx16_cx_sqrt_4, S1.lp60Cx16_cx_sqrt_inv_4, S1.lp60Cx16_cx_sqrt_5, S1.lp60Cx16_cx_sqrt_inv_5, S1.lp60Cx16_cx_sqrt_6, S1.lp60Cx16_cx_sqrt_inv_6, S1.lp60Cx16_cx_sqrt_7, S1.lp60Cx16_cx_sqrt_inv_7, S1.lp60Cx16_cx_sqrt_8, S1.lp60Cx16_cx_sqrt_inv_8, S1.lp60Cx16_cx_sqrt_9, S1.lp60Cx16_cx_sqrt_inv_9, S1.lp60Cx16_cx_sqrt_10, S1.lp60Cx16_cx_sqrt_inv_10, S1.lp60Cx16_cx_sqrt_11, S1.lp60Cx16_cx_sqrt_inv_11, S1.lp60Cx16_cx_sqrt_12, S1.lp60Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp60Cx16_cx_sqrt_eq_zero, S1.lp60Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp60Cx16_cx_sqrt_2, S1.lp60Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp60Cx16_cx_sqrt_3, S1.lp60Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp60Cx16_cx_sqrt_4, S1.lp60Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp60Cx16_cx_sqrt_5, S1.lp60Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp60Cx16_cx_sqrt_6, S1.lp60Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp60Cx16_cx_sqrt_7, S1.lp60Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp60Cx16_cx_sqrt_8, S1.lp60Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp60Cx16_cx_sqrt_9, S1.lp60Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp60Cx16_cx_sqrt_10, S1.lp60Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp60Cx16_cx_sqrt_11, S1.lp60Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp60Cx16_cx_sqrt_12, S1.lp60Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule38_listRule27.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" then (3 : ℂ) else if s = "c" then (2 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule38_listRule27, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp60Cx16_cx_sqrt_eq_zero, S1.lp60Cx16_cx_sqrt_one, S1.lp60Cx16_cx_sqrt_2, S1.lp60Cx16_cx_sqrt_inv_2, S1.lp60Cx16_cx_sqrt_3, S1.lp60Cx16_cx_sqrt_inv_3, S1.lp60Cx16_cx_sqrt_4, S1.lp60Cx16_cx_sqrt_inv_4, S1.lp60Cx16_cx_sqrt_5, S1.lp60Cx16_cx_sqrt_inv_5, S1.lp60Cx16_cx_sqrt_6, S1.lp60Cx16_cx_sqrt_inv_6, S1.lp60Cx16_cx_sqrt_7, S1.lp60Cx16_cx_sqrt_inv_7, S1.lp60Cx16_cx_sqrt_8, S1.lp60Cx16_cx_sqrt_inv_8, S1.lp60Cx16_cx_sqrt_9, S1.lp60Cx16_cx_sqrt_inv_9, S1.lp60Cx16_cx_sqrt_10, S1.lp60Cx16_cx_sqrt_inv_10, S1.lp60Cx16_cx_sqrt_11, S1.lp60Cx16_cx_sqrt_inv_11, S1.lp60Cx16_cx_sqrt_12, S1.lp60Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp60Cx16_cx_sqrt_eq_zero, S1.lp60Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp60Cx16_cx_sqrt_2, S1.lp60Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp60Cx16_cx_sqrt_3, S1.lp60Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp60Cx16_cx_sqrt_4, S1.lp60Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp60Cx16_cx_sqrt_5, S1.lp60Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp60Cx16_cx_sqrt_6, S1.lp60Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp60Cx16_cx_sqrt_7, S1.lp60Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp60Cx16_cx_sqrt_8, S1.lp60Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp60Cx16_cx_sqrt_9, S1.lp60Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp60Cx16_cx_sqrt_10, S1.lp60Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp60Cx16_cx_sqrt_11, S1.lp60Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp60Cx16_cx_sqrt_12, S1.lp60Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule38_listRule27, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule38_listRule27, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp60Cx16_cx_sqrt_eq_zero, S1.lp60Cx16_cx_sqrt_one, S1.lp60Cx16_cx_sqrt_2, S1.lp60Cx16_cx_sqrt_inv_2, S1.lp60Cx16_cx_sqrt_3, S1.lp60Cx16_cx_sqrt_inv_3, S1.lp60Cx16_cx_sqrt_4, S1.lp60Cx16_cx_sqrt_inv_4, S1.lp60Cx16_cx_sqrt_5, S1.lp60Cx16_cx_sqrt_inv_5, S1.lp60Cx16_cx_sqrt_6, S1.lp60Cx16_cx_sqrt_inv_6, S1.lp60Cx16_cx_sqrt_7, S1.lp60Cx16_cx_sqrt_inv_7, S1.lp60Cx16_cx_sqrt_8, S1.lp60Cx16_cx_sqrt_inv_8, S1.lp60Cx16_cx_sqrt_9, S1.lp60Cx16_cx_sqrt_inv_9, S1.lp60Cx16_cx_sqrt_10, S1.lp60Cx16_cx_sqrt_inv_10, S1.lp60Cx16_cx_sqrt_11, S1.lp60Cx16_cx_sqrt_inv_11, S1.lp60Cx16_cx_sqrt_12, S1.lp60Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp60Cx16_cx_sqrt_eq_zero, S1.lp60Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp60Cx16_cx_sqrt_2, S1.lp60Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp60Cx16_cx_sqrt_3, S1.lp60Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp60Cx16_cx_sqrt_4, S1.lp60Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp60Cx16_cx_sqrt_5, S1.lp60Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp60Cx16_cx_sqrt_6, S1.lp60Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp60Cx16_cx_sqrt_7, S1.lp60Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp60Cx16_cx_sqrt_8, S1.lp60Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp60Cx16_cx_sqrt_9, S1.lp60Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp60Cx16_cx_sqrt_10, S1.lp60Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp60Cx16_cx_sqrt_11, S1.lp60Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp60Cx16_cx_sqrt_12, S1.lp60Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp60Cx2.r117_counterexample_complex). -/
theorem rule38_counterexample_complex : ¬ rule38.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule38.conditions rule38.body rule38.result rule38.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (3 : ℂ) else if s = "c" then (2 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "b" then (3 : ℂ) else if s = "c" then (2 : ℂ) else 0) (1 : ℂ) rule38.body (by simp [rule38, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1_1.lp60Cx2_cx_sqrt_eq_zero, S1_1.lp60Cx2_cx_sqrt_one, S1_1.lp60Cx2_cx_sqrt_2, S1_1.lp60Cx2_cx_sqrt_inv_2, S1_1.lp60Cx2_cx_sqrt_3, S1_1.lp60Cx2_cx_sqrt_inv_3, S1_1.lp60Cx2_cx_sqrt_4, S1_1.lp60Cx2_cx_sqrt_inv_4, S1_1.lp60Cx2_cx_sqrt_5, S1_1.lp60Cx2_cx_sqrt_inv_5, S1_1.lp60Cx2_cx_sqrt_6, S1_1.lp60Cx2_cx_sqrt_inv_6, S1_1.lp60Cx2_cx_sqrt_7, S1_1.lp60Cx2_cx_sqrt_inv_7, S1_1.lp60Cx2_cx_sqrt_8, S1_1.lp60Cx2_cx_sqrt_inv_8, S1_1.lp60Cx2_cx_sqrt_9, S1_1.lp60Cx2_cx_sqrt_inv_9, S1_1.lp60Cx2_cx_sqrt_10, S1_1.lp60Cx2_cx_sqrt_inv_10, S1_1.lp60Cx2_cx_sqrt_11, S1_1.lp60Cx2_cx_sqrt_inv_11, S1_1.lp60Cx2_cx_sqrt_12, S1_1.lp60Cx2_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1_1.lp60Cx2_cx_sqrt_eq_zero, S1_1.lp60Cx2_cx_sqrt_one, cx_sin_one, cx_cos_one, S1_1.lp60Cx2_cx_sqrt_2, S1_1.lp60Cx2_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1_1.lp60Cx2_cx_sqrt_3, S1_1.lp60Cx2_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1_1.lp60Cx2_cx_sqrt_4, S1_1.lp60Cx2_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1_1.lp60Cx2_cx_sqrt_5, S1_1.lp60Cx2_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1_1.lp60Cx2_cx_sqrt_6, S1_1.lp60Cx2_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1_1.lp60Cx2_cx_sqrt_7, S1_1.lp60Cx2_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1_1.lp60Cx2_cx_sqrt_8, S1_1.lp60Cx2_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1_1.lp60Cx2_cx_sqrt_9, S1_1.lp60Cx2_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1_1.lp60Cx2_cx_sqrt_10, S1_1.lp60Cx2_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1_1.lp60Cx2_cx_sqrt_11, S1_1.lp60Cx2_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1_1.lp60Cx2_cx_sqrt_12, S1_1.lp60Cx2_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule38, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1_1.lp60Cx2_cx_sqrt_eq_zero, S1_1.lp60Cx2_cx_sqrt_one, S1_1.lp60Cx2_cx_sqrt_2, S1_1.lp60Cx2_cx_sqrt_inv_2, S1_1.lp60Cx2_cx_sqrt_3, S1_1.lp60Cx2_cx_sqrt_inv_3, S1_1.lp60Cx2_cx_sqrt_4, S1_1.lp60Cx2_cx_sqrt_inv_4, S1_1.lp60Cx2_cx_sqrt_5, S1_1.lp60Cx2_cx_sqrt_inv_5, S1_1.lp60Cx2_cx_sqrt_6, S1_1.lp60Cx2_cx_sqrt_inv_6, S1_1.lp60Cx2_cx_sqrt_7, S1_1.lp60Cx2_cx_sqrt_inv_7, S1_1.lp60Cx2_cx_sqrt_8, S1_1.lp60Cx2_cx_sqrt_inv_8, S1_1.lp60Cx2_cx_sqrt_9, S1_1.lp60Cx2_cx_sqrt_inv_9, S1_1.lp60Cx2_cx_sqrt_10, S1_1.lp60Cx2_cx_sqrt_inv_10, S1_1.lp60Cx2_cx_sqrt_11, S1_1.lp60Cx2_cx_sqrt_inv_11, S1_1.lp60Cx2_cx_sqrt_12, S1_1.lp60Cx2_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1_1.lp60Cx2_cx_sqrt_eq_zero, S1_1.lp60Cx2_cx_sqrt_one, cx_sin_one, cx_cos_one, S1_1.lp60Cx2_cx_sqrt_2, S1_1.lp60Cx2_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1_1.lp60Cx2_cx_sqrt_3, S1_1.lp60Cx2_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1_1.lp60Cx2_cx_sqrt_4, S1_1.lp60Cx2_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1_1.lp60Cx2_cx_sqrt_5, S1_1.lp60Cx2_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1_1.lp60Cx2_cx_sqrt_6, S1_1.lp60Cx2_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1_1.lp60Cx2_cx_sqrt_7, S1_1.lp60Cx2_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1_1.lp60Cx2_cx_sqrt_8, S1_1.lp60Cx2_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1_1.lp60Cx2_cx_sqrt_9, S1_1.lp60Cx2_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1_1.lp60Cx2_cx_sqrt_10, S1_1.lp60Cx2_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1_1.lp60Cx2_cx_sqrt_11, S1_1.lp60Cx2_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1_1.lp60Cx2_cx_sqrt_12, S1_1.lp60Cx2_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule38.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" then (3 : ℂ) else if s = "c" then (2 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule38, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1_1.lp60Cx2_cx_sqrt_eq_zero, S1_1.lp60Cx2_cx_sqrt_one, S1_1.lp60Cx2_cx_sqrt_2, S1_1.lp60Cx2_cx_sqrt_inv_2, S1_1.lp60Cx2_cx_sqrt_3, S1_1.lp60Cx2_cx_sqrt_inv_3, S1_1.lp60Cx2_cx_sqrt_4, S1_1.lp60Cx2_cx_sqrt_inv_4, S1_1.lp60Cx2_cx_sqrt_5, S1_1.lp60Cx2_cx_sqrt_inv_5, S1_1.lp60Cx2_cx_sqrt_6, S1_1.lp60Cx2_cx_sqrt_inv_6, S1_1.lp60Cx2_cx_sqrt_7, S1_1.lp60Cx2_cx_sqrt_inv_7, S1_1.lp60Cx2_cx_sqrt_8, S1_1.lp60Cx2_cx_sqrt_inv_8, S1_1.lp60Cx2_cx_sqrt_9, S1_1.lp60Cx2_cx_sqrt_inv_9, S1_1.lp60Cx2_cx_sqrt_10, S1_1.lp60Cx2_cx_sqrt_inv_10, S1_1.lp60Cx2_cx_sqrt_11, S1_1.lp60Cx2_cx_sqrt_inv_11, S1_1.lp60Cx2_cx_sqrt_12, S1_1.lp60Cx2_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1_1.lp60Cx2_cx_sqrt_eq_zero, S1_1.lp60Cx2_cx_sqrt_one, cx_sin_one, cx_cos_one, S1_1.lp60Cx2_cx_sqrt_2, S1_1.lp60Cx2_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1_1.lp60Cx2_cx_sqrt_3, S1_1.lp60Cx2_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1_1.lp60Cx2_cx_sqrt_4, S1_1.lp60Cx2_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1_1.lp60Cx2_cx_sqrt_5, S1_1.lp60Cx2_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1_1.lp60Cx2_cx_sqrt_6, S1_1.lp60Cx2_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1_1.lp60Cx2_cx_sqrt_7, S1_1.lp60Cx2_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1_1.lp60Cx2_cx_sqrt_8, S1_1.lp60Cx2_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1_1.lp60Cx2_cx_sqrt_9, S1_1.lp60Cx2_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1_1.lp60Cx2_cx_sqrt_10, S1_1.lp60Cx2_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1_1.lp60Cx2_cx_sqrt_11, S1_1.lp60Cx2_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1_1.lp60Cx2_cx_sqrt_12, S1_1.lp60Cx2_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule38, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule38, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1_1.lp60Cx2_cx_sqrt_eq_zero, S1_1.lp60Cx2_cx_sqrt_one, S1_1.lp60Cx2_cx_sqrt_2, S1_1.lp60Cx2_cx_sqrt_inv_2, S1_1.lp60Cx2_cx_sqrt_3, S1_1.lp60Cx2_cx_sqrt_inv_3, S1_1.lp60Cx2_cx_sqrt_4, S1_1.lp60Cx2_cx_sqrt_inv_4, S1_1.lp60Cx2_cx_sqrt_5, S1_1.lp60Cx2_cx_sqrt_inv_5, S1_1.lp60Cx2_cx_sqrt_6, S1_1.lp60Cx2_cx_sqrt_inv_6, S1_1.lp60Cx2_cx_sqrt_7, S1_1.lp60Cx2_cx_sqrt_inv_7, S1_1.lp60Cx2_cx_sqrt_8, S1_1.lp60Cx2_cx_sqrt_inv_8, S1_1.lp60Cx2_cx_sqrt_9, S1_1.lp60Cx2_cx_sqrt_inv_9, S1_1.lp60Cx2_cx_sqrt_10, S1_1.lp60Cx2_cx_sqrt_inv_10, S1_1.lp60Cx2_cx_sqrt_11, S1_1.lp60Cx2_cx_sqrt_inv_11, S1_1.lp60Cx2_cx_sqrt_12, S1_1.lp60Cx2_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1_1.lp60Cx2_cx_sqrt_eq_zero, S1_1.lp60Cx2_cx_sqrt_one, cx_sin_one, cx_cos_one, S1_1.lp60Cx2_cx_sqrt_2, S1_1.lp60Cx2_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1_1.lp60Cx2_cx_sqrt_3, S1_1.lp60Cx2_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1_1.lp60Cx2_cx_sqrt_4, S1_1.lp60Cx2_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1_1.lp60Cx2_cx_sqrt_5, S1_1.lp60Cx2_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1_1.lp60Cx2_cx_sqrt_6, S1_1.lp60Cx2_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1_1.lp60Cx2_cx_sqrt_7, S1_1.lp60Cx2_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1_1.lp60Cx2_cx_sqrt_8, S1_1.lp60Cx2_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1_1.lp60Cx2_cx_sqrt_9, S1_1.lp60Cx2_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1_1.lp60Cx2_cx_sqrt_10, S1_1.lp60Cx2_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1_1.lp60Cx2_cx_sqrt_11, S1_1.lp60Cx2_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1_1.lp60Cx2_cx_sqrt_12, S1_1.lp60Cx2_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem pureTransfer_holds (C : Calc I) : listRule15_transfer.HoldsIn I := by
  show AntiderivRecHolds I "x" listRule15_transfer.conditions listRule15_transfer.body
    listRule15_transfer.result listRule15_transfer.integrals
  refine antiderivRec_lin2 C _ (Toolkit.Statements.factor "a" "b" (.var "p")) (Toolkit.Statements.factor "a" "b" (Toolkit.Statements.increment "p"))
    (Toolkit.Statements.offset "a" "b" "c" "d") (Toolkit.Statements.ratio "b" "d") (by decide) (by decide) ?_
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [listRule15_transfer])
  norm_num [Cond.Holds, Defined, eval] at hb
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [listRule15_transfer, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [listRule15_transfer, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hp] at h0
  norm_num [listRule15_transfer, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hn, hp] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [listRule15_transfer, Toolkit.Statements.factor, Toolkit.Statements.monomial, Toolkit.Statements.offset, Toolkit.Statements.ratio, Toolkit.Statements.increment,
    Defined, Ok, eval, Expr.varList, hn, hp, Toolkit.affineTransfer_readNext hp, Toolkit.affineTransfer_readInv, hb]
  all_goals try solve | grind -ring
  rw [Toolkit.raisePower _ p (by grind), Toolkit.exchange (env "a") _ (env "c") (env "d") (t^n) hb]
  ring

theorem listRule15_transfer_real : listRule15_transfer.Holds .real :=
  pureTransfer_holds Calc.real

theorem listRule15_transfer_complex : listRule15_transfer.Holds .complex :=
  pureTransfer_holds Calc.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at b = 3, c = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi1133r27_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule38_listRule27_counterexample_real : ¬ rule38_listRule27.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule38_listRule27.conditions rule38_listRule27.body rule38_listRule27.result rule38_listRule27.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (3 : ℝ) else if s = "c" then (2 : ℝ) else 0) (1 : ℝ) ?_ (Eventually.of_forall fun w => by simp [rule38_listRule27, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)))
    (fun h w => w * (((rule38_listRule27.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" then (3 : ℝ) else if s = "c" then (2 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule38_listRule27, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule38_listRule27, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule38_listRule27, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 1, d = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1133r15_counterexample_real and rubi1133r15_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule15_counterexample_real : ¬ listRule15.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule15.conditions listRule15.body listRule15.result listRule15.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "d" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [listRule15, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [listRule15, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule15.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "d" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [listRule15, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule15, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, d = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1133r15_counterexample_real and rubi1133r15_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule15_counterexample_complex : ¬ listRule15.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule15.conditions listRule15.body listRule15.result listRule15.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "d" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [listRule15, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [listRule15, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule15.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" ∨ s = "d" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [listRule15, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule15, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.3 #15** with `b (n (p + 1) + 1) ≠ 0`. -/
theorem integrationRec49_rubi1133r15Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule15_nondegenerate.conditions listRule15_nondegenerate.body listRule15_nondegenerate.result listRule15_nondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "b" * (env "n" * (env "p" + 1) + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0)) (by simp [listRule15_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule15_nondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule15_nondegenerate, Defined, eval, hkp] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule15_nondegenerate.body →
      (j < 0 → w ≠ 0) ∧ (q < 0 → (env "a" + env "b" * w ^ j) ≠ 0) := by
    intro w h
    simp [listRule15_nondegenerate, Defined, eval, hkn, hkp] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule15_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1', h2'⟩ := hD w hw
    simp [Defined, eval, hkn, hkp]
    exact ⟨h1', h2'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1', h2'⟩ := hD w hw
    simp [listRule15_nondegenerate, Defined, eval, recEnv, hkn, hkp1, Toolkit.integrationRec49_toInt?_neg_one]
    exact ⟨⟨h1', fun h => h2' (by omega)⟩, left_ne_zero_of_mul hW, right_ne_zero_of_mul hW⟩
  · simp only [listRule15_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t ^ j) ^ q) t := by
      convert hΦ using 1
      simp [eval, hkn, hkp]
    have hEF : eval I (Function.update env "x" t) listRule15_nondegenerate.body =
        (env "a" + env "b" * t ^ j) ^ q * (env "c" + env "d" * t ^ j) := by
      simp [listRule15_nondegenerate, eval, hkn, hkp]
    have hfun : (fun w => eval I (recEnv env (listRule15_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule15_nondegenerate.result) =
        fun w => env "d" * w * (env "a" + env "b" * w ^ j) ^ (q + 1) * (env "b" * (env "n" * (env "p" + 1) + 1))⁻¹ + -1 * (env "a" * env "d" + -1 * env "b" * env "c" * (env "n" * (env "p" + 1) + 1)) * (env "b" * (env "n" * (env "p" + 1) + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [listRule15_nondegenerate, eval, recEnv, hkn, hkp1, Toolkit.integrationRec49_toInt?_neg_one]
    rw [hfun, hEF]
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hu : (env "a" + env "b" * t ^ j) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : (env "a" + env "b" * t ^ j) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have key : (j : 𝕜) * t ^ (j - 1) * t = (j : 𝕜) * t ^ j := by
      rcases em (j = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ j - 1 := by
          by_cases h : j < 0
          · exact Or.inl (ht.1 h)
          · exact Or.inr (by omega)
        rw [show t ^ j = t ^ (j - 1) * t by rw [← Toolkit.integrationRec49_zpow_succ_of _ _ h', sub_add_cancel]]
        ring
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ j) (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b")).const_add (env "a")
    refine (((((hasDerivAt_id' t).const_mul (env "d")).mul (HasDerivAt.comp t
      (hasDerivAt_zpow (q + 1) _ hu) hin)).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.integrationRec49_zpow_succ_of _ _ hu0]
    generalize (env "a" + env "b" * t ^ j) ^ q = Y
    generalize t ^ (j - 1) = R at key ⊢
    generalize t ^ j = T at key ⊢
    simp only [hn, hp] at hW ⊢
    set u := (env "b" * ((j : 𝕜) * ((q : 𝕜) + 1) + 1))⁻¹ with hu_def
    have hU : env "b" * ((j : 𝕜) * ((q : 𝕜) + 1) + 1) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    push_cast
    linear_combination (Y * (env "c" + env "d" * T)) * hU + (u * Y * env "d" * ((q : 𝕜) + 1) * env "b") * key

theorem listRule15_nondegenerate_real : listRule15_nondegenerate.Holds .real :=
  integrationRec49_rubi1133r15Nondeg_holds Interp.real

theorem listRule15_nondegenerate_complex : listRule15_nondegenerate.Holds .complex :=
  integrationRec49_rubi1133r15Nondeg_holds Interp.complex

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

/-- 1.1.3.3 #30 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule41_fractional_counterexample_real : ¬rule41.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule41 h (by simp [rule41, List.lookup])
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [rule41])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule41, h0, h0.ne', pow_pos h0 2, S1.pow_four v]
      have hn := S1.near_facts h1 h2
      real_near hn)
  real_defined [rule41] at hΦ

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

/-- 1.1.3.3 #29 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule40_fractional_counterexample_real : ¬rule40.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined rule40 h
    (by simp [rule40, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [rule40, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats, S1.thirds, S1.defs_more, S1.more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule40, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats,
        S1.thirds, S1.defs_more, S1.more_vals])
  real_defined [rule40, substAtF, List.lookup, S1.section1StatedCounterexamplesH_root_one, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats,
    S1.thirds, S1.defs_more, S1.more_vals] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.3 #31: splitting into two integrals. -/
theorem rubi1133r31_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule42.conditions
      rule42.body rule42.result
      rule42.integrals := by
  intro env hcs t hF
  simp [rule42, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.noInt_3_4 I, Toolkit.noInt_4 I, false_or] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 4) (4⁻¹) :=
    hba.mono fun x h => (PowerAlg.combo K al (-1) (0) (1) (4⁻¹) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 4) (3 * 4⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 4) (3 * 4⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbaw := al.ne_zero _ _ hba
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x ^ 4 = 0 ∨ P.powDefined (c + d * x ^ 4) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow (a + b * t ^ 4) (4⁻¹) = (P.pow (a + b * t ^ 4) (3 * 4⁻¹))⁻¹ * (a + b * t ^ 4) :=
    by
    have h := (PowerAlg.combo K al (-1) (0) (1) (4⁻¹) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 4) (3 * 4⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 4) (4⁻¹) = W2 at *
  generalize hz1 : a + b * t ^ 4 = z1 at *
  generalize hz4 : c + d * t ^ 4 = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rule42_fractional_real : rule42.HoldsF .real :=
  rubi1133r31_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real

theorem rule42_fractional_complex : rule42.HoldsF .complex :=
  rubi1133r31_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex

/-- 1.1.3.3 #32: splitting into two integrals. -/
theorem rubi1133r32_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule44.conditions
      rule44.body rule44.result
      rule44.integrals := by
  intro env hcs t hF
  simp [rule44, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.noInt_2_3 I, Toolkit.noInt_3 I, false_or] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, he1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 3) (3⁻¹) :=
    hba.mono fun x h => (PowerAlg.combo K al (-1) (0) (1) (3⁻¹) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 3) (2 * 3⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 3) (2 * 3⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbaw := al.ne_zero _ _ hba
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x ^ 3 = 0 ∨ P.powDefined (c + d * x ^ 3) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow (a + b * t ^ 3) (3⁻¹) = (P.pow (a + b * t ^ 3) (2 * 3⁻¹))⁻¹ * (a + b * t ^ 3) :=
    by
    have h := (PowerAlg.combo K al (-1) (0) (1) (3⁻¹) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 3) (2 * 3⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 3) (3⁻¹) = W2 at *
  generalize hz1 : a + b * t ^ 3 = z1 at *
  generalize hz4 : c + d * t ^ 3 = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rule44_fractional_real : rule44.HoldsF .real :=
  rubi1133r32_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real

theorem rule44_fractional_complex : rule44.HoldsF .complex :=
  rubi1133r32_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex

omit [CharZero 𝕜] in
/-- 1.1.3.3 #37: rewriting as the same integral. -/
theorem rubi1133r37_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule50.conditions
      rule50.body rule50.result
      rule50.integrals := by
  intro env hcs t hF
  simp [rule50, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule50_fractional_real : rule50.HoldsF .real :=
  rubi1133r37_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule50_fractional_complex : rule50.HoldsF .complex :=
  rubi1133r37_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.3.3 #50: rewriting as the same integral. -/
theorem rubi1133r50_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule64.conditions
      rule64.body rule64.result
      rule64.integrals := by
  intro env hcs t hF
  simp [rule64, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule64_fractional_real : rule64.HoldsF .real :=
  rubi1133r50_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule64_fractional_complex : rule64.HoldsF .complex :=
  rubi1133r50_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.1.3.3 #56: `(a + b x^n)^p (c + d x^(-n))^q = (a + b x^n)^p (d + c x^n)^q / x^(n q)` for an
integer `q`. -/
theorem rule72_fractional_real : rule72.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule72.conditions
    rule72.body rule72.result
      rule72.integrals
  intro env hcs t hF
  simp [rule72, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p,
    env "q" = q, env "mn" = mn at *
  simp only [S1.section1StatedRewrites_pow_r, S1.section1StatedRewrites_def_r] at *
  obtain ⟨rfl, ⟨l, hl⟩, -⟩ := hcs
  rw [Interp.real.toInt?_eq] at hl
  subst hl
  obtain ⟨⟨hX, hA⟩, -, hC⟩ := hF
  have hP := hX.and hC
  have hY : ∀ᶠ x in 𝓝 t, d + c * x ^ n ≠ 0 := hP.mono fun x h => by
    have := S1_1.ne_of_def h.2
    rw [Toolkit.flip_eq d c h.1] at this
    exact right_ne_zero_of_mul this
  refine ⟨⟨⟨⟨hX, hA⟩, hX, hY.mono fun x h => Or.inr ⟨h, l, rfl⟩⟩, hX.mono fun x h => def_mul l h,
    hX.mono fun x h => Or.inl (by rw [Toolkit.section1StatedRewrites_pow_mul_int l h]; exact zpow_ne_zero _ (Toolkit.npow_inv h).2)⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  have h0 := hX.self_of_nhds
  rw [Real.rpow_neg_one, Toolkit.section1StatedRewrites_pow_mul_int l h0, Toolkit.flip_eq d c h0]
  simp only [Real.rpow_intCast]
  rw [mul_zpow, inv_zpow]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.Statements.ratio _root_.OSR.Toolkit.Statements.offset _root_.OSR.Toolkit.Statements.combine
  _root_.OSR.Toolkit.Statements.increment _root_.OSR.Toolkit.Statements.monomial _root_.OSR.Toolkit.Statements.factor
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #15: `c + d x^n = (c - a d / b) + (d / b) (a + b x^n)`. -/
theorem pureTransfer_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule15_transfer.conditions
      listRule15_transfer.body
      listRule15_transfer.result listRule15_transfer.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [listRule15_transfer])
  simp [CondF, DefinedF, evalF] at hb
  simp [listRule15_transfer, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hN, hA⟩, -⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (c - a * (d * b⁻¹))).add (h2.const_mul (d * b⁻¹)) using 1
  rw [K.pow_add_one p hA0]
  field_simp
  ring

theorem listRule15_transfer_fractional_real : listRule15_transfer.HoldsF .real :=
  pureTransfer_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule15_transfer_fractional_complex : listRule15_transfer.HoldsF .complex :=
  pureTransfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S1_1_3_3
