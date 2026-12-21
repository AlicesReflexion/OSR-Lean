module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.HyperbolicRepairSolve
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Handoff.Next2Rubi676Support
public import OSR.Handoff.NextInvSupport
public import OSR.Handoff.Trig4Support
public import OSR.Handoff.TrinomialSupport
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C6.S6.Lemmas
public import OSR.Rubi.C6.S6_7_6.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Lp62Cx13
public import OSR.Toolkit.Lp62Cx6
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section6

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_7_6

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: with m = 1 (other metavariables 0) the conditions hold and the integrand is defined near x = 1.0, but the result is not defined at x = 1.0 (Lean theorem OSR.Lp53RefR7.r46_counterexample_real). -/
theorem rule8_counterexample_real : ¬ rule8.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule8.conditions rule8.body rule8.result rule8.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "m" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule8, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule8, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule8.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "m" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule8, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule8, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule8, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp62Cx13_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx13.rubi676r6_counterexample_complex). -/
theorem rule6_counterexample_complex : ¬ rule6.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule6.conditions rule6.body rule6.result rule6.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "d" ∨ s = "m" ∨ s = "n" ∨ s = "p" then 1 else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "d" ∨ s = "m" ∨ s = "n" ∨ s = "p" then 1 else 0) (1 : ℂ) rule6.body (by simp [rule6, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, cx_sqrt_eq_zero, cx_sqrt_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sqrt_12, cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [cx_sqrt_eq_zero, cx_sqrt_one, cx_sin_one, cx_cos_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sin_2, cx_cos_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sin_3, cx_cos_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sin_4, cx_cos_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sin_5, cx_cos_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sin_6, cx_cos_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sin_7, cx_cos_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sin_8, cx_cos_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sin_9, cx_cos_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sin_10, cx_cos_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sin_11, cx_cos_11, cx_sqrt_12, cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule6, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, cx_sqrt_eq_zero, cx_sqrt_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sqrt_12, cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [cx_sqrt_eq_zero, cx_sqrt_one, cx_sin_one, cx_cos_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sin_2, cx_cos_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sin_3, cx_cos_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sin_4, cx_cos_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sin_5, cx_cos_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sin_6, cx_cos_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sin_7, cx_cos_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sin_8, cx_cos_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sin_9, cx_cos_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sin_10, cx_cos_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sin_11, cx_cos_11, cx_sqrt_12, cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule6.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "d" ∨ s = "m" ∨ s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule6, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, cx_sqrt_eq_zero, cx_sqrt_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sqrt_12, cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [cx_sqrt_eq_zero, cx_sqrt_one, cx_sin_one, cx_cos_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sin_2, cx_cos_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sin_3, cx_cos_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sin_4, cx_cos_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sin_5, cx_cos_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sin_6, cx_cos_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sin_7, cx_cos_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sin_8, cx_cos_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sin_9, cx_cos_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sin_10, cx_cos_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sin_11, cx_cos_11, cx_sqrt_12, cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule6, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule6, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, cx_sqrt_eq_zero, cx_sqrt_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sqrt_12, cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [cx_sqrt_eq_zero, cx_sqrt_one, cx_sin_one, cx_cos_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sin_2, cx_cos_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sin_3, cx_cos_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sin_4, cx_cos_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sin_5, cx_cos_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sin_6, cx_cos_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sin_7, cx_cos_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sin_8, cx_cos_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sin_9, cx_cos_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sin_10, cx_cos_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sin_11, cx_cos_11, cx_sqrt_12, cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx13.rubi676r8_counterexample_complex). -/
theorem rule8_listRule8_counterexample_complex : ¬ rule8_listRule8.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule8_listRule8.conditions rule8_listRule8.body rule8_listRule8.result rule8_listRule8.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "d" ∨ s = "m" ∨ s = "n" then 1 else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "d" ∨ s = "m" ∨ s = "n" then 1 else 0) (1 : ℂ) rule8_listRule8.body (by simp [rule8_listRule8, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, cx_sqrt_eq_zero, cx_sqrt_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sqrt_12, cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [cx_sqrt_eq_zero, cx_sqrt_one, cx_sin_one, cx_cos_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sin_2, cx_cos_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sin_3, cx_cos_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sin_4, cx_cos_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sin_5, cx_cos_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sin_6, cx_cos_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sin_7, cx_cos_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sin_8, cx_cos_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sin_9, cx_cos_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sin_10, cx_cos_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sin_11, cx_cos_11, cx_sqrt_12, cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule8_listRule8, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, cx_sqrt_eq_zero, cx_sqrt_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sqrt_12, cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [cx_sqrt_eq_zero, cx_sqrt_one, cx_sin_one, cx_cos_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sin_2, cx_cos_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sin_3, cx_cos_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sin_4, cx_cos_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sin_5, cx_cos_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sin_6, cx_cos_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sin_7, cx_cos_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sin_8, cx_cos_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sin_9, cx_cos_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sin_10, cx_cos_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sin_11, cx_cos_11, cx_sqrt_12, cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule8_listRule8.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "d" ∨ s = "m" ∨ s = "n" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule8_listRule8, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, cx_sqrt_eq_zero, cx_sqrt_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sqrt_12, cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [cx_sqrt_eq_zero, cx_sqrt_one, cx_sin_one, cx_cos_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sin_2, cx_cos_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sin_3, cx_cos_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sin_4, cx_cos_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sin_5, cx_cos_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sin_6, cx_cos_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sin_7, cx_cos_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sin_8, cx_cos_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sin_9, cx_cos_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sin_10, cx_cos_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sin_11, cx_cos_11, cx_sqrt_12, cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule8_listRule8, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule8_listRule8, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, cx_sqrt_eq_zero, cx_sqrt_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sqrt_12, cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [cx_sqrt_eq_zero, cx_sqrt_one, cx_sin_one, cx_cos_one, cx_sqrt_2, cx_sqrt_inv_2, cx_sin_2, cx_cos_2, cx_sqrt_3, cx_sqrt_inv_3, cx_sin_3, cx_cos_3, cx_sqrt_4, cx_sqrt_inv_4, cx_sin_4, cx_cos_4, cx_sqrt_5, cx_sqrt_inv_5, cx_sin_5, cx_cos_5, cx_sqrt_6, cx_sqrt_inv_6, cx_sin_6, cx_cos_6, cx_sqrt_7, cx_sqrt_inv_7, cx_sin_7, cx_cos_7, cx_sqrt_8, cx_sqrt_inv_8, cx_sin_8, cx_cos_8, cx_sqrt_9, cx_sqrt_inv_9, cx_sin_9, cx_cos_9, cx_sqrt_10, cx_sqrt_inv_10, cx_sin_10, cx_cos_10, cx_sqrt_11, cx_sqrt_inv_11, cx_sin_11, cx_cos_11, cx_sqrt_12, cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx6.r46_counterexample_complex). -/
theorem rule8_counterexample_complex : ¬ rule8.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule8.conditions rule8.body rule8.result rule8.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "m" then (1 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "m" then (1 : ℂ) else 0) (1 : ℂ) rule8.body (by simp [rule8, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx6_cx_sqrt_eq_zero, Toolkit.lp62Cx6_cx_sqrt_one, Toolkit.lp62Cx6_cx_sqrt_2, Toolkit.lp62Cx6_cx_sqrt_inv_2, Toolkit.lp62Cx6_cx_sqrt_3, Toolkit.lp62Cx6_cx_sqrt_inv_3, Toolkit.lp62Cx6_cx_sqrt_4, Toolkit.lp62Cx6_cx_sqrt_inv_4, Toolkit.lp62Cx6_cx_sqrt_5, Toolkit.lp62Cx6_cx_sqrt_inv_5, Toolkit.lp62Cx6_cx_sqrt_6, Toolkit.lp62Cx6_cx_sqrt_inv_6, Toolkit.lp62Cx6_cx_sqrt_7, Toolkit.lp62Cx6_cx_sqrt_inv_7, Toolkit.lp62Cx6_cx_sqrt_8, Toolkit.lp62Cx6_cx_sqrt_inv_8, Toolkit.lp62Cx6_cx_sqrt_9, Toolkit.lp62Cx6_cx_sqrt_inv_9, Toolkit.lp62Cx6_cx_sqrt_10, Toolkit.lp62Cx6_cx_sqrt_inv_10, Toolkit.lp62Cx6_cx_sqrt_11, Toolkit.lp62Cx6_cx_sqrt_inv_11, Toolkit.lp62Cx6_cx_sqrt_12, Toolkit.lp62Cx6_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx6_cx_sqrt_eq_zero, Toolkit.lp62Cx6_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx6_cx_sqrt_2, Toolkit.lp62Cx6_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx6_cx_sqrt_3, Toolkit.lp62Cx6_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx6_cx_sqrt_4, Toolkit.lp62Cx6_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx6_cx_sqrt_5, Toolkit.lp62Cx6_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx6_cx_sqrt_6, Toolkit.lp62Cx6_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx6_cx_sqrt_7, Toolkit.lp62Cx6_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx6_cx_sqrt_8, Toolkit.lp62Cx6_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx6_cx_sqrt_9, Toolkit.lp62Cx6_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx6_cx_sqrt_10, Toolkit.lp62Cx6_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx6_cx_sqrt_11, Toolkit.lp62Cx6_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx6_cx_sqrt_12, Toolkit.lp62Cx6_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule8, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx6_cx_sqrt_eq_zero, Toolkit.lp62Cx6_cx_sqrt_one, Toolkit.lp62Cx6_cx_sqrt_2, Toolkit.lp62Cx6_cx_sqrt_inv_2, Toolkit.lp62Cx6_cx_sqrt_3, Toolkit.lp62Cx6_cx_sqrt_inv_3, Toolkit.lp62Cx6_cx_sqrt_4, Toolkit.lp62Cx6_cx_sqrt_inv_4, Toolkit.lp62Cx6_cx_sqrt_5, Toolkit.lp62Cx6_cx_sqrt_inv_5, Toolkit.lp62Cx6_cx_sqrt_6, Toolkit.lp62Cx6_cx_sqrt_inv_6, Toolkit.lp62Cx6_cx_sqrt_7, Toolkit.lp62Cx6_cx_sqrt_inv_7, Toolkit.lp62Cx6_cx_sqrt_8, Toolkit.lp62Cx6_cx_sqrt_inv_8, Toolkit.lp62Cx6_cx_sqrt_9, Toolkit.lp62Cx6_cx_sqrt_inv_9, Toolkit.lp62Cx6_cx_sqrt_10, Toolkit.lp62Cx6_cx_sqrt_inv_10, Toolkit.lp62Cx6_cx_sqrt_11, Toolkit.lp62Cx6_cx_sqrt_inv_11, Toolkit.lp62Cx6_cx_sqrt_12, Toolkit.lp62Cx6_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx6_cx_sqrt_eq_zero, Toolkit.lp62Cx6_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx6_cx_sqrt_2, Toolkit.lp62Cx6_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx6_cx_sqrt_3, Toolkit.lp62Cx6_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx6_cx_sqrt_4, Toolkit.lp62Cx6_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx6_cx_sqrt_5, Toolkit.lp62Cx6_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx6_cx_sqrt_6, Toolkit.lp62Cx6_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx6_cx_sqrt_7, Toolkit.lp62Cx6_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx6_cx_sqrt_8, Toolkit.lp62Cx6_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx6_cx_sqrt_9, Toolkit.lp62Cx6_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx6_cx_sqrt_10, Toolkit.lp62Cx6_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx6_cx_sqrt_11, Toolkit.lp62Cx6_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx6_cx_sqrt_12, Toolkit.lp62Cx6_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule8.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "m" then (1 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule8, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx6_cx_sqrt_eq_zero, Toolkit.lp62Cx6_cx_sqrt_one, Toolkit.lp62Cx6_cx_sqrt_2, Toolkit.lp62Cx6_cx_sqrt_inv_2, Toolkit.lp62Cx6_cx_sqrt_3, Toolkit.lp62Cx6_cx_sqrt_inv_3, Toolkit.lp62Cx6_cx_sqrt_4, Toolkit.lp62Cx6_cx_sqrt_inv_4, Toolkit.lp62Cx6_cx_sqrt_5, Toolkit.lp62Cx6_cx_sqrt_inv_5, Toolkit.lp62Cx6_cx_sqrt_6, Toolkit.lp62Cx6_cx_sqrt_inv_6, Toolkit.lp62Cx6_cx_sqrt_7, Toolkit.lp62Cx6_cx_sqrt_inv_7, Toolkit.lp62Cx6_cx_sqrt_8, Toolkit.lp62Cx6_cx_sqrt_inv_8, Toolkit.lp62Cx6_cx_sqrt_9, Toolkit.lp62Cx6_cx_sqrt_inv_9, Toolkit.lp62Cx6_cx_sqrt_10, Toolkit.lp62Cx6_cx_sqrt_inv_10, Toolkit.lp62Cx6_cx_sqrt_11, Toolkit.lp62Cx6_cx_sqrt_inv_11, Toolkit.lp62Cx6_cx_sqrt_12, Toolkit.lp62Cx6_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx6_cx_sqrt_eq_zero, Toolkit.lp62Cx6_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx6_cx_sqrt_2, Toolkit.lp62Cx6_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx6_cx_sqrt_3, Toolkit.lp62Cx6_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx6_cx_sqrt_4, Toolkit.lp62Cx6_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx6_cx_sqrt_5, Toolkit.lp62Cx6_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx6_cx_sqrt_6, Toolkit.lp62Cx6_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx6_cx_sqrt_7, Toolkit.lp62Cx6_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx6_cx_sqrt_8, Toolkit.lp62Cx6_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx6_cx_sqrt_9, Toolkit.lp62Cx6_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx6_cx_sqrt_10, Toolkit.lp62Cx6_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx6_cx_sqrt_11, Toolkit.lp62Cx6_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx6_cx_sqrt_12, Toolkit.lp62Cx6_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule8, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule8, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx6_cx_sqrt_eq_zero, Toolkit.lp62Cx6_cx_sqrt_one, Toolkit.lp62Cx6_cx_sqrt_2, Toolkit.lp62Cx6_cx_sqrt_inv_2, Toolkit.lp62Cx6_cx_sqrt_3, Toolkit.lp62Cx6_cx_sqrt_inv_3, Toolkit.lp62Cx6_cx_sqrt_4, Toolkit.lp62Cx6_cx_sqrt_inv_4, Toolkit.lp62Cx6_cx_sqrt_5, Toolkit.lp62Cx6_cx_sqrt_inv_5, Toolkit.lp62Cx6_cx_sqrt_6, Toolkit.lp62Cx6_cx_sqrt_inv_6, Toolkit.lp62Cx6_cx_sqrt_7, Toolkit.lp62Cx6_cx_sqrt_inv_7, Toolkit.lp62Cx6_cx_sqrt_8, Toolkit.lp62Cx6_cx_sqrt_inv_8, Toolkit.lp62Cx6_cx_sqrt_9, Toolkit.lp62Cx6_cx_sqrt_inv_9, Toolkit.lp62Cx6_cx_sqrt_10, Toolkit.lp62Cx6_cx_sqrt_inv_10, Toolkit.lp62Cx6_cx_sqrt_11, Toolkit.lp62Cx6_cx_sqrt_inv_11, Toolkit.lp62Cx6_cx_sqrt_12, Toolkit.lp62Cx6_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx6_cx_sqrt_eq_zero, Toolkit.lp62Cx6_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx6_cx_sqrt_2, Toolkit.lp62Cx6_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx6_cx_sqrt_3, Toolkit.lp62Cx6_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx6_cx_sqrt_4, Toolkit.lp62Cx6_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx6_cx_sqrt_5, Toolkit.lp62Cx6_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx6_cx_sqrt_6, Toolkit.lp62Cx6_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx6_cx_sqrt_7, Toolkit.lp62Cx6_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx6_cx_sqrt_8, Toolkit.lp62Cx6_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx6_cx_sqrt_9, Toolkit.lp62Cx6_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx6_cx_sqrt_10, Toolkit.lp62Cx6_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx6_cx_sqrt_11, Toolkit.lp62Cx6_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx6_cx_sqrt_12, Toolkit.lp62Cx6_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]) | skip)
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

def next2Rubi676Basic_slope {f : ℝ → ℝ} {u t : ℝ} (_ : HasDerivAt f u t) : ℝ := u

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_6_r6 with non-degeneracy conditions (numerically checked) -/
def rule6_nondegenerate : CRule where
  id := "integration.rubi_6_7_6_r6_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "m", "p"]
  conditions := [.eq (.var "p") (.int 1),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "b") (.var "n")) (.int 0)]
  priority := 9822
  description := "RUBI 6.7.6 #6"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:6" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#6"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]) | skip)
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1000000 in
theorem rule6_nondegenerate_real : rule6_nondegenerate.Holds .real := by
  refine Next2Rubi676.direct _ (leftTerm rule6_nondegenerate.result) (rule6_nondegenerate.integrals[0]!.2) (lastCoefficient rule6_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have hz := hF.self_of_nhds
    trigSimp [rule6_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm] at hz
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have hz := hF.self_of_nhds
    trigSimp [rule6_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hn] at hz
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have im1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have hm1 : Interp.real.toInt? (env "m"+(-1)) = some (m+(-1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hn1 : Interp.real.toInt? (env "n"+(1)) = some (n+(1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have ep := hc (.eq (.var "p") (.int 1)) (by simp [rule6_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval] at ep
  have g1 := hc (.gt (.var "m") (.int 0)) (by simp [rule6_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g1
  have g2 := hc (.ne (.app2 .mul (.var "b") (.var "n")) (.int 0)) (by simp [rule6_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g2
  have hmPos : 0 < m := by
    change 0 < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have denominator : ((env "b" * env "n")) ≠ 0 := by trigSimp [mul_eq_zero] at g2 ⊢; tauto
  have denFactors := denominator
  simp only [ne_eq, mul_eq_zero, not_or] at denFactors
  repeat' casesm* _ ∧ _
  have domains (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rule6_nondegenerate.body) :
      (n < 0 → (Interp.real.fn .sech (env "a"+env "b"*v)) ≠ 0) := by
    trigSimp [rule6_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep] at hv
    tauto
  have tanhDef (z : ℝ) : Interp.real.fnDefined .tanh z := trivial
  have sechDef (z : ℝ) : Interp.real.fnDefined .sech z := trivial
  have sinhDef (z : ℝ) : Interp.real.fnDefined .sinh z := trivial
  have coshDef (z : ℝ) : Interp.real.fnDefined .cosh z := trivial
  have cschDef (z : ℝ) : Interp.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := Iff.rfl
  have cothDef (z : ℝ) : Interp.real.fnDefined .coth z ↔ Real.sinh z ≠ 0 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rule6_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · filter_upwards [hF] with v hv
    have h := domains v hv
    have hneg : n < 0 → (Interp.real.fn .sech (env "a"+env "b"*v)) ≠ 0 := by intro hlt; apply h; omega
    trigObligation (trigSimp [rule6_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · have ht := domains t hF.self_of_nhds
    have valid : (Interp.real.fn .sech (env "a"+env "b"*t)) ≠ 0 ∨ 0 ≤ n := by
      by_cases hk : n<0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have du := Next2Rubi676.powerDeriv (Next2Rubi676.affineDeriv (env "c") (env "d") t) m (Or.inr (le_of_lt hmPos))
    have df := (Next2Rubi676.sechDeriv _).comp t (Next2Rubi676.affineDeriv (env "a") (env "b") t)
    have dv := Next2Rubi676.powerDeriv df n valid
    have dp := ((du.const_mul (-1:ℝ)).mul dv).mul_const ((env "b" * env "n"))⁻¹
    refine ⟨next2Rubi676Basic_slope dp, ?_, ?_⟩
    · trigSimp [rule6_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, next2Rubi676Basic_slope] at dp ⊢
      exact dp
    · trigSimp [rule6_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, next2Rubi676Basic_slope]
      have nz : (Interp.real.fn .sech (env "a"+env "b"*t)) ≠ 0 := by
        change (1 / Real.cosh (env "a"+env "b"*t)) ≠ 0
        exact div_ne_zero one_ne_zero (Real.cosh_pos _).ne'
      have step : (Interp.real.fn .sech (env "a"+env "b"*t))^n = (Interp.real.fn .sech (env "a"+env "b"*t))^(n-1)*(Interp.real.fn .sech (env "a"+env "b"*t)) := by
        simpa only [show n-1+1=n by omega] using consecutive (Interp.real.fn .sech (env "a"+env "b"*t)) (n-1) (Or.inl nz)
      simp only [← em, ← en, step]
      field_simp [denominator]
      ring_nf

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_6_r7 with non-degeneracy conditions (numerically checked) -/
def rule7_nondegenerate : CRule where
  id := "integration.rubi_6_7_6_r7_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "m", "p"]
  conditions := [.eq (.var "p") (.int 1),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "b") (.var "n")) (.int 0)]
  priority := 9823
  description := "RUBI 6.7.6 #7"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:7" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#7"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]) | skip)
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1000000 in
theorem rule7_nondegenerate_real : rule7_nondegenerate.Holds .real := by
  refine Next2Rubi676.direct _ (leftTerm rule7_nondegenerate.result) (rule7_nondegenerate.integrals[0]!.2) (lastCoefficient rule7_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have hz := hF.self_of_nhds
    trigSimp [rule7_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm] at hz
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have hz := hF.self_of_nhds
    trigSimp [rule7_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hn] at hz
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have im1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have hm1 : Interp.real.toInt? (env "m"+(-1)) = some (m+(-1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hn1 : Interp.real.toInt? (env "n"+(1)) = some (n+(1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have ep := hc (.eq (.var "p") (.int 1)) (by simp [rule7_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval] at ep
  have g1 := hc (.gt (.var "m") (.int 0)) (by simp [rule7_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g1
  have g2 := hc (.ne (.app2 .mul (.var "b") (.var "n")) (.int 0)) (by simp [rule7_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g2
  have hmPos : 0 < m := by
    change 0 < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have denominator : ((env "b" * env "n")) ≠ 0 := by trigSimp [mul_eq_zero] at g2 ⊢; tauto
  have denFactors := denominator
  simp only [ne_eq, mul_eq_zero, not_or] at denFactors
  repeat' casesm* _ ∧ _
  have domains (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rule7_nondegenerate.body) :
      (n < 0 → (Interp.real.fn .csch (env "a"+env "b"*v)) ≠ 0) ∧ Real.sinh (env "a"+env "b"*v) ≠ 0 := by
    change (n < 0 → (Interp.real.fn .csch (env "a"+env "b"*v)) ≠ 0) ∧ Interp.real.fnDefined .csch (env "a"+env "b"*v)
    trigSimp [rule7_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep] at hv
    tauto
  have tanhDef (z : ℝ) : Interp.real.fnDefined .tanh z := trivial
  have sechDef (z : ℝ) : Interp.real.fnDefined .sech z := trivial
  have sinhDef (z : ℝ) : Interp.real.fnDefined .sinh z := trivial
  have coshDef (z : ℝ) : Interp.real.fnDefined .cosh z := trivial
  have cschDef (z : ℝ) : Interp.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := Iff.rfl
  have cothDef (z : ℝ) : Interp.real.fnDefined .coth z ↔ Real.sinh z ≠ 0 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rule7_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · filter_upwards [hF] with v hv
    have h := domains v hv
    rcases h with ⟨h, pole⟩
    have argNonzero : env "a"+env "b"*v ≠ 0 := by intro hh; rw [hh,Real.sinh_zero] at pole; exact pole rfl
    have hneg : n < 0 → (Interp.real.fn .csch (env "a"+env "b"*v)) ≠ 0 := by intro hlt; apply h; omega
    trigObligation (trigSimp [rule7_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · have ht := domains t hF.self_of_nhds
    rcases ht with ⟨ht, pole⟩
    have valid : (Interp.real.fn .csch (env "a"+env "b"*t)) ≠ 0 ∨ 0 ≤ n := by
      by_cases hk : n<0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have du := Next2Rubi676.powerDeriv (Next2Rubi676.affineDeriv (env "c") (env "d") t) m (Or.inr (le_of_lt hmPos))
    have df := (Next2Rubi676.cschDeriv pole).comp t (Next2Rubi676.affineDeriv (env "a") (env "b") t)
    have dv := Next2Rubi676.powerDeriv df n valid
    have dp := ((du.const_mul (-1:ℝ)).mul dv).mul_const ((env "b" * env "n"))⁻¹
    refine ⟨next2Rubi676Basic_slope dp, ?_, ?_⟩
    · trigSimp [rule7_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, next2Rubi676Basic_slope] at dp ⊢
      exact dp
    · trigSimp [rule7_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, ep, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, next2Rubi676Basic_slope]
      have nz : (Interp.real.fn .csch (env "a"+env "b"*t)) ≠ 0 := by
        change (1 / Real.sinh (env "a"+env "b"*t)) ≠ 0
        exact div_ne_zero one_ne_zero pole
      have step : (Interp.real.fn .csch (env "a"+env "b"*t))^n = (Interp.real.fn .csch (env "a"+env "b"*t))^(n-1)*(Interp.real.fn .csch (env "a"+env "b"*t)) := by
        simpa only [show n-1+1=n by omega] using consecutive (Interp.real.fn .csch (env "a"+env "b"*t)) (n-1) (Or.inl nz)
      simp only [← em, ← en, step]
      field_simp [denominator]
      ring_nf

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_6_r8 with non-degeneracy conditions (numerically checked) -/
def rule8_nondegenerate : CRule where
  id := "integration.rubi_6_7_6_r8_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))) (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9824
  description := "RUBI 6.7.6 #8"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:8" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#8"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]) | skip)
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1000000 in
theorem rule8_nondegenerate_real : rule8_nondegenerate.Holds .real := by
  refine Next2Rubi676.direct _ (leftTerm rule8_nondegenerate.result) (rule8_nondegenerate.integrals[0]!.2) (lastCoefficient rule8_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have hz := hF.self_of_nhds
    trigSimp [rule8_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm] at hz
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have hz := hF.self_of_nhds
    trigSimp [rule8_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hn] at hz
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have im1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have hm1 : Interp.real.toInt? (env "m"+(-1)) = some (m+(-1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hn1 : Interp.real.toInt? (env "n"+(1)) = some (n+(1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have g1 := hc (.gt (.var "m") (.int 0)) (by simp [rule8_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g1
  have g3 := hc (.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule8_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g3
  have hmPos : 0 < m := by
    change 0 < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have denominator : ((env "b" * (env "n" + (1)))) ≠ 0 := by trigSimp [mul_eq_zero] at g3 ⊢; tauto
  have denFactors := denominator
  simp only [ne_eq, mul_eq_zero, not_or] at denFactors
  repeat' casesm* _ ∧ _
  have domains (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rule8_nondegenerate.body) :
      (n < 0 → (Interp.real.fn .tanh (env "a"+env "b"*v)) ≠ 0) := by
    trigSimp [rule8_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at hv
    tauto
  have tanhDef (z : ℝ) : Interp.real.fnDefined .tanh z := trivial
  have sechDef (z : ℝ) : Interp.real.fnDefined .sech z := trivial
  have sinhDef (z : ℝ) : Interp.real.fnDefined .sinh z := trivial
  have coshDef (z : ℝ) : Interp.real.fnDefined .cosh z := trivial
  have cschDef (z : ℝ) : Interp.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := Iff.rfl
  have cothDef (z : ℝ) : Interp.real.fnDefined .coth z ↔ Real.sinh z ≠ 0 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rule8_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · filter_upwards [hF] with v hv
    have h := domains v hv
    have hneg : (n+1) < 0 → (Interp.real.fn .tanh (env "a"+env "b"*v)) ≠ 0 := by intro hlt; apply h; omega
    trigObligation (trigSimp [rule8_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · have ht := domains t hF.self_of_nhds
    have valid : (Interp.real.fn .tanh (env "a"+env "b"*t)) ≠ 0 ∨ 0 ≤ (n+1) := by
      by_cases hk : (n+1)<0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have du := Next2Rubi676.powerDeriv (Next2Rubi676.affineDeriv (env "c") (env "d") t) m (Or.inr (le_of_lt hmPos))
    have df := (Next2Rubi676.tanhDeriv _).comp t (Next2Rubi676.affineDeriv (env "a") (env "b") t)
    have dv := Next2Rubi676.powerDeriv df (n+1) valid
    have dp := (du.mul dv).mul_const ((env "b" * (env "n" + (1))))⁻¹
    refine ⟨next2Rubi676Basic_slope dp, ?_, ?_⟩
    · trigSimp [rule8_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, next2Rubi676Basic_slope] at dp ⊢
      exact dp
    · trigSimp [rule8_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, next2Rubi676Basic_slope]
      simp only [← em, ← en]
      field_simp [denominator]
      ring_nf

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_6_r9 with non-degeneracy conditions (numerically checked) -/
def rule9_nondegenerate : CRule where
  id := "integration.rubi_6_7_6_r9_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))) (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9825
  description := "RUBI 6.7.6 #9"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:9" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#9"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]) | skip)
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1000000 in
theorem rule9_nondegenerate_real : rule9_nondegenerate.Holds .real := by
  refine Next2Rubi676.direct _ (leftTerm rule9_nondegenerate.result) (rule9_nondegenerate.integrals[0]!.2) (lastCoefficient rule9_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have hz := hF.self_of_nhds
    trigSimp [rule9_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm] at hz
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have hz := hF.self_of_nhds
    trigSimp [rule9_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hn] at hz
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have im1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have hm1 : Interp.real.toInt? (env "m"+(-1)) = some (m+(-1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hn1 : Interp.real.toInt? (env "n"+(1)) = some (n+(1)) := (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have g1 := hc (.gt (.var "m") (.int 0)) (by simp [rule9_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g1
  have g3 := hc (.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rule9_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g3
  have hmPos : 0 < m := by
    change 0 < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have denominator : ((env "b" * (env "n" + (1)))) ≠ 0 := by trigSimp [mul_eq_zero] at g3 ⊢; tauto
  have denFactors := denominator
  simp only [ne_eq, mul_eq_zero, not_or] at denFactors
  repeat' casesm* _ ∧ _
  have domains (v : ℝ) (hv : Defined Interp.real (Function.update env "x" v) rule9_nondegenerate.body) :
      (n < 0 → (Interp.real.fn .coth (env "a"+env "b"*v)) ≠ 0) ∧ Real.sinh (env "a"+env "b"*v) ≠ 0 := by
    change (n < 0 → (Interp.real.fn .coth (env "a"+env "b"*v)) ≠ 0) ∧ Interp.real.fnDefined .csch (env "a"+env "b"*v)
    trigSimp [rule9_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at hv
    tauto
  have tanhDef (z : ℝ) : Interp.real.fnDefined .tanh z := trivial
  have sechDef (z : ℝ) : Interp.real.fnDefined .sech z := trivial
  have sinhDef (z : ℝ) : Interp.real.fnDefined .sinh z := trivial
  have coshDef (z : ℝ) : Interp.real.fnDefined .cosh z := trivial
  have cschDef (z : ℝ) : Interp.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := Iff.rfl
  have cothDef (z : ℝ) : Interp.real.fnDefined .coth z ↔ Real.sinh z ≠ 0 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rule9_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · filter_upwards [hF] with v hv
    have h := domains v hv
    rcases h with ⟨h, pole⟩
    have argNonzero : env "a"+env "b"*v ≠ 0 := by intro hh; rw [hh,Real.sinh_zero] at pole; exact pole rfl
    have hneg : (n+1) < 0 → (Interp.real.fn .coth (env "a"+env "b"*v)) ≠ 0 := by intro hlt; apply h; omega
    trigObligation (trigSimp [rule9_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · have ht := domains t hF.self_of_nhds
    rcases ht with ⟨ht, pole⟩
    have valid : (Interp.real.fn .coth (env "a"+env "b"*t)) ≠ 0 ∨ 0 ≤ (n+1) := by
      by_cases hk : (n+1)<0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have du := Next2Rubi676.powerDeriv (Next2Rubi676.affineDeriv (env "c") (env "d") t) m (Or.inr (le_of_lt hmPos))
    have df := (Next2Rubi676.cothDeriv pole).comp t (Next2Rubi676.affineDeriv (env "a") (env "b") t)
    have dv := Next2Rubi676.powerDeriv df (n+1) valid
    have dp := ((du.const_mul (-1:ℝ)).mul dv).mul_const ((env "b" * (env "n" + (1))))⁻¹
    refine ⟨next2Rubi676Basic_slope dp, ?_, ?_⟩
    · trigSimp [rule9_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, next2Rubi676Basic_slope] at dp ⊢
      exact dp
    · trigSimp [rule9_nondegenerate, leftTerm, lastCoefficient, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, next2Rubi676Basic_slope]
      simp only [← em, ← en]
      field_simp [denominator]
      ring_nf

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at d = 1, m = 1, n = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi676r6_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule6_counterexample_real : ¬ rule6.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule6.conditions rule6.body rule6.result rule6.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "d" ∨ s = "m" ∨ s = "n" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rule6, Cond.Holds, Defined, eval, Interp.real, S6.iv0, S6.iv1, S6.iv2, S6.iv3, S6.iv4, S6.ivm1, S6.ivm2, S6.ivm3, S6.ivm4, S6.ivm5, S6.ivm6, S6.ivm7, S6.ivm8, S6.ivm9, S6.ivm10, S6.ivm11, S6.ivm12, S6.ivnat, S6.ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact S6.iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, S6.ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact S6.iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact S6.iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule6, Defined, eval, Interp.real, S6.iv0, S6.iv1, S6.iv2, S6.iv3, S6.iv4, S6.ivm1, S6.ivm2, S6.ivm3, S6.ivm4, S6.ivm5, S6.ivm6, S6.ivm7, S6.ivm8, S6.ivm9, S6.ivm10, S6.ivm11, S6.ivm12, S6.ivnat, S6.ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact S6.iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, S6.ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact S6.iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact S6.iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule6.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "d" ∨ s = "m" ∨ s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule6, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule6, Defined, eval, Interp.real, S6.iv0, S6.iv1, S6.iv2, S6.iv3, S6.iv4, S6.ivm1, S6.ivm2, S6.ivm3, S6.ivm4, S6.ivm5, S6.ivm6, S6.ivm7, S6.ivm8, S6.ivm9, S6.ivm10, S6.ivm11, S6.ivm12, S6.ivnat, S6.ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, m = 1, n = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi676r7_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule7_counterexample_real : ¬ rule7.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule7.conditions rule7.body rule7.result rule7.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "m" ∨ s = "n" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rule7, Cond.Holds, Defined, eval, Interp.real, S6.iv0, S6.iv1, S6.iv2, S6.iv3, S6.iv4, S6.ivm1, S6.ivm2, S6.ivm3, S6.ivm4, S6.ivm5, S6.ivm6, S6.ivm7, S6.ivm8, S6.ivm9, S6.ivm10, S6.ivm11, S6.ivm12, S6.ivnat, S6.ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact S6.iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, S6.ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact S6.iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact S6.iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule7, Defined, eval, Interp.real, S6.iv0, S6.iv1, S6.iv2, S6.iv3, S6.iv4, S6.ivm1, S6.ivm2, S6.ivm3, S6.ivm4, S6.ivm5, S6.ivm6, S6.ivm7, S6.ivm8, S6.ivm9, S6.ivm10, S6.ivm11, S6.ivm12, S6.ivnat, S6.ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact S6.iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, S6.ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact S6.iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact S6.iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule7.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "m" ∨ s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule7, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule7, Defined, eval, Interp.real, S6.iv0, S6.iv1, S6.iv2, S6.iv3, S6.iv4, S6.ivm1, S6.ivm2, S6.ivm3, S6.ivm4, S6.ivm5, S6.ivm6, S6.ivm7, S6.ivm8, S6.ivm9, S6.ivm10, S6.ivm11, S6.ivm12, S6.ivnat, S6.ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at d = 1, m = 1, n = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi676r8_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule8_listRule8_counterexample_real : ¬ rule8_listRule8.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule8_listRule8.conditions rule8_listRule8.body rule8_listRule8.result rule8_listRule8.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "d" ∨ s = "m" ∨ s = "n" then 1 else 0) (1 : ℝ) (by simp [rule8_listRule8, Cond.Holds, Defined, eval, Interp.real, S6.iv0, S6.iv1, S6.iv2, S6.iv3, S6.iv4, S6.ivm1, S6.ivm2, S6.ivm3, S6.ivm4, S6.ivm5, S6.ivm6, S6.ivm7, S6.ivm8, S6.ivm9, S6.ivm10, S6.ivm11, S6.ivm12, S6.ivnat, S6.ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact S6.iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, S6.ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact S6.iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact S6.iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule8_listRule8, Defined, eval, Interp.real, S6.iv0, S6.iv1, S6.iv2, S6.iv3, S6.iv4, S6.ivm1, S6.ivm2, S6.ivm3, S6.ivm4, S6.ivm5, S6.ivm6, S6.ivm7, S6.ivm8, S6.ivm9, S6.ivm10, S6.ivm11, S6.ivm12, S6.ivnat, S6.ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact S6.iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, S6.ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact S6.iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact S6.iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule8_listRule8.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "d" ∨ s = "m" ∨ s = "n" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule8_listRule8, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule8_listRule8, Defined, eval, Interp.real, S6.iv0, S6.iv1, S6.iv2, S6.iv3, S6.iv4, S6.ivm1, S6.ivm2, S6.ivm3, S6.ivm4, S6.ivm5, S6.ivm6, S6.ivm7, S6.ivm8, S6.ivm9, S6.ivm10, S6.ivm11, S6.ivm12, S6.ivnat, S6.ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, m = 1, n = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi676r9_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule9_counterexample_real : ¬ rule9.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule9.conditions rule9.body rule9.result rule9.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "m" ∨ s = "n" then 1 else 0) (1 : ℝ) (by simp [rule9, Cond.Holds, Defined, eval, Interp.real, S6.iv0, S6.iv1, S6.iv2, S6.iv3, S6.iv4, S6.ivm1, S6.ivm2, S6.ivm3, S6.ivm4, S6.ivm5, S6.ivm6, S6.ivm7, S6.ivm8, S6.ivm9, S6.ivm10, S6.ivm11, S6.ivm12, S6.ivnat, S6.ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact S6.iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, S6.ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact S6.iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact S6.iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule9, Defined, eval, Interp.real, S6.iv0, S6.iv1, S6.iv2, S6.iv3, S6.iv4, S6.ivm1, S6.ivm2, S6.ivm3, S6.ivm4, S6.ivm5, S6.ivm6, S6.ivm7, S6.ivm8, S6.ivm9, S6.ivm10, S6.ivm11, S6.ivm12, S6.ivnat, S6.ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact S6.iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, S6.ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact S6.iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact S6.iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule9.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "m" ∨ s = "n" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule9, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule9, Defined, eval, Interp.real, S6.iv0, S6.iv1, S6.iv2, S6.iv3, S6.iv4, S6.ivm1, S6.ivm2, S6.ivm3, S6.ivm4, S6.ivm5, S6.ivm6, S6.ivm7, S6.ivm8, S6.ivm9, S6.ivm10, S6.ivm11, S6.ivm12, S6.ivnat, S6.ivneg, recEnv] at h <;> norm_num at h

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.7.6 #6: lowering `m` by 1. -/
theorem rubi676r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule6_nondegenerate.conditions
      rule6_nondegenerate.body rule6_nondegenerate.result
      rule6_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule6_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  simp only [K.pow_one] at *
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.tanh_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sech (a + b * v)) hb3.self_of_nhds
    (chain (f := fun v => a + b * v) (Toolkit.section6_sech_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 hp1
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow ((I.fn Op1.cosh (a + b * t))⁻¹) n = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  have hsc2 := fc.hsq (a + b * t)
  generalize I.fn Op1.sinh (a + b * t) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W3 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  rubi676r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF .complex :=
  rubi676r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #7: lowering `m` by 1. -/
theorem rubi676r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions
      rule7_nondegenerate.body rule7_nondegenerate.result
      rule7_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule7_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  simp only [K.pow_one] at *
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.coth_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.csch (a + b * v)) hb3.self_of_nhds
    (chain (f := fun v => a + b * v) (Toolkit.section6_csch_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 hp1
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow ((I.fn Op1.sinh (a + b * t))⁻¹) n = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  have hsc2 := fc.hsq (a + b * t)
  generalize I.fn Op1.sinh (a + b * t) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W3 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real :=
  rubi676r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF .complex :=
  rubi676r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #8: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi676r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule8_nondegenerate.conditions
      rule8_nondegenerate.body rule8_nondegenerate.result
      rule8_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule8_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := fc.tanh_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.tanh (a + b * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.tanh (a + b * v)) hd2.self_of_nhds
    (chain (f := fun v => a + b * v) (Toolkit.tanh_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.tanh (a + b * t)) (n + 1) = P.pow (I.fn Op1.tanh (a + b * t)) n *
    (I.fn Op1.tanh (a + b * t)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow (I.fn Op1.sinh (a + b * t) * (I.fn Op1.cosh (a + b * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (I.fn Op1.sinh (a + b * t) * (I.fn Op1.cosh (a + b * t))⁻¹) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (a + b * t)
  generalize I.fn Op1.sinh (a + b * t) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W4 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb40
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule8_nondegenerate_fractional_real : rule8_nondegenerate.HoldsF .real :=
  rubi676r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule8_nondegenerate_fractional_complex : rule8_nondegenerate.HoldsF .complex :=
  rubi676r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.7.6 #9: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi676r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule9_nondegenerate.conditions
      rule9_nondegenerate.body rule9_nondegenerate.result
      rule9_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule9_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := fc.coth_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.coth (a + b * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.coth (a + b * v)) hd2.self_of_nhds
    (chain (f := fun v => a + b * v) (Toolkit.coth_d fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.coth (a + b * t)) (n + 1) = P.pow (I.fn Op1.coth (a + b * t)) n *
    (I.fn Op1.coth (a + b * t)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow (I.fn Op1.cosh (a + b * t) * (I.fn Op1.sinh (a + b * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (I.fn Op1.cosh (a + b * t) * (I.fn Op1.sinh (a + b * t))⁻¹) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (a + b * t)
  generalize I.fn Op1.sinh (a + b * t) = sh1 at *
  generalize I.fn Op1.cosh (a + b * t) = ch1 at *
  generalize P.pow (c + d * t) m = W4 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb40
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real :=
  rubi676r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF .complex :=
  rubi676r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

end

end OSR.Rubi.S6_7_6
