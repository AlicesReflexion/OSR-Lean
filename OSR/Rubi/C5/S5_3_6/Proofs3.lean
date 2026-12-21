module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.BinomialOpen
public import OSR.Handoff.Next2ArcoshDomain
public import OSR.Handoff.Next2HyperSupport
public import OSR.Handoff.NextInvPowers
public import OSR.Handoff.NextInvSupport
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C5.S5_3.Lemmas
public import OSR.Rubi.C5.S5_3_6.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.IntegrationRec211
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_3_6

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the antiderivative is undefined there (Lean theorem OSR.Lp60Cx26.rubi536r55_counterexample_complex). -/
theorem rule57_counterexample_complex : ¬ rule57.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule57.conditions rule57.body rule57.result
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
  refine not_antiderivHoldsUnder (fun s => if s = "a" then (-2 : ℂ) else if s = "c" then (1 : ℂ) else if s = "d" then (4 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "a" then (-2 : ℂ) else if s = "c" then (1 : ℂ) else if s = "d" then (4 : ℂ) else 0) (1 : ℂ) rule57.body (by simp [rule57, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S5_3.lp60Cx26_cx_sqrt_eq_zero, S5_3.lp60Cx26_cx_sqrt_one, S5_3.lp60Cx26_cx_sqrt_2, S5_3.lp60Cx26_cx_sqrt_inv_2, S5_3.lp60Cx26_cx_sqrt_3, S5_3.lp60Cx26_cx_sqrt_inv_3, S5_3.lp60Cx26_cx_sqrt_4, S5_3.lp60Cx26_cx_sqrt_inv_4, S5_3.lp60Cx26_cx_sqrt_5, S5_3.lp60Cx26_cx_sqrt_inv_5, S5_3.lp60Cx26_cx_sqrt_6, S5_3.lp60Cx26_cx_sqrt_inv_6, S5_3.lp60Cx26_cx_sqrt_7, S5_3.lp60Cx26_cx_sqrt_inv_7, S5_3.lp60Cx26_cx_sqrt_8, S5_3.lp60Cx26_cx_sqrt_inv_8, S5_3.lp60Cx26_cx_sqrt_9, S5_3.lp60Cx26_cx_sqrt_inv_9, S5_3.lp60Cx26_cx_sqrt_10, S5_3.lp60Cx26_cx_sqrt_inv_10, S5_3.lp60Cx26_cx_sqrt_11, S5_3.lp60Cx26_cx_sqrt_inv_11, S5_3.lp60Cx26_cx_sqrt_12, S5_3.lp60Cx26_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S5_3.lp60Cx26_cx_sqrt_eq_zero, S5_3.lp60Cx26_cx_sqrt_one, cx_sin_one, cx_cos_one, S5_3.lp60Cx26_cx_sqrt_2, S5_3.lp60Cx26_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S5_3.lp60Cx26_cx_sqrt_3, S5_3.lp60Cx26_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S5_3.lp60Cx26_cx_sqrt_4, S5_3.lp60Cx26_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S5_3.lp60Cx26_cx_sqrt_5, S5_3.lp60Cx26_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S5_3.lp60Cx26_cx_sqrt_6, S5_3.lp60Cx26_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S5_3.lp60Cx26_cx_sqrt_7, S5_3.lp60Cx26_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S5_3.lp60Cx26_cx_sqrt_8, S5_3.lp60Cx26_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S5_3.lp60Cx26_cx_sqrt_9, S5_3.lp60Cx26_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S5_3.lp60Cx26_cx_sqrt_10, S5_3.lp60Cx26_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S5_3.lp60Cx26_cx_sqrt_11, S5_3.lp60Cx26_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S5_3.lp60Cx26_cx_sqrt_12, S5_3.lp60Cx26_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule57, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S5_3.lp60Cx26_cx_sqrt_eq_zero, S5_3.lp60Cx26_cx_sqrt_one, S5_3.lp60Cx26_cx_sqrt_2, S5_3.lp60Cx26_cx_sqrt_inv_2, S5_3.lp60Cx26_cx_sqrt_3, S5_3.lp60Cx26_cx_sqrt_inv_3, S5_3.lp60Cx26_cx_sqrt_4, S5_3.lp60Cx26_cx_sqrt_inv_4, S5_3.lp60Cx26_cx_sqrt_5, S5_3.lp60Cx26_cx_sqrt_inv_5, S5_3.lp60Cx26_cx_sqrt_6, S5_3.lp60Cx26_cx_sqrt_inv_6, S5_3.lp60Cx26_cx_sqrt_7, S5_3.lp60Cx26_cx_sqrt_inv_7, S5_3.lp60Cx26_cx_sqrt_8, S5_3.lp60Cx26_cx_sqrt_inv_8, S5_3.lp60Cx26_cx_sqrt_9, S5_3.lp60Cx26_cx_sqrt_inv_9, S5_3.lp60Cx26_cx_sqrt_10, S5_3.lp60Cx26_cx_sqrt_inv_10, S5_3.lp60Cx26_cx_sqrt_11, S5_3.lp60Cx26_cx_sqrt_inv_11, S5_3.lp60Cx26_cx_sqrt_12, S5_3.lp60Cx26_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S5_3.lp60Cx26_cx_sqrt_eq_zero, S5_3.lp60Cx26_cx_sqrt_one, cx_sin_one, cx_cos_one, S5_3.lp60Cx26_cx_sqrt_2, S5_3.lp60Cx26_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S5_3.lp60Cx26_cx_sqrt_3, S5_3.lp60Cx26_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S5_3.lp60Cx26_cx_sqrt_4, S5_3.lp60Cx26_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S5_3.lp60Cx26_cx_sqrt_5, S5_3.lp60Cx26_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S5_3.lp60Cx26_cx_sqrt_6, S5_3.lp60Cx26_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S5_3.lp60Cx26_cx_sqrt_7, S5_3.lp60Cx26_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S5_3.lp60Cx26_cx_sqrt_8, S5_3.lp60Cx26_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S5_3.lp60Cx26_cx_sqrt_9, S5_3.lp60Cx26_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S5_3.lp60Cx26_cx_sqrt_10, S5_3.lp60Cx26_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S5_3.lp60Cx26_cx_sqrt_11, S5_3.lp60Cx26_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S5_3.lp60Cx26_cx_sqrt_12, S5_3.lp60Cx26_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done)))) ?_
  · simp [rule57, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S5_3.lp60Cx26_cx_sqrt_eq_zero, S5_3.lp60Cx26_cx_sqrt_one, S5_3.lp60Cx26_cx_sqrt_2, S5_3.lp60Cx26_cx_sqrt_inv_2, S5_3.lp60Cx26_cx_sqrt_3, S5_3.lp60Cx26_cx_sqrt_inv_3, S5_3.lp60Cx26_cx_sqrt_4, S5_3.lp60Cx26_cx_sqrt_inv_4, S5_3.lp60Cx26_cx_sqrt_5, S5_3.lp60Cx26_cx_sqrt_inv_5, S5_3.lp60Cx26_cx_sqrt_6, S5_3.lp60Cx26_cx_sqrt_inv_6, S5_3.lp60Cx26_cx_sqrt_7, S5_3.lp60Cx26_cx_sqrt_inv_7, S5_3.lp60Cx26_cx_sqrt_8, S5_3.lp60Cx26_cx_sqrt_inv_8, S5_3.lp60Cx26_cx_sqrt_9, S5_3.lp60Cx26_cx_sqrt_inv_9, S5_3.lp60Cx26_cx_sqrt_10, S5_3.lp60Cx26_cx_sqrt_inv_10, S5_3.lp60Cx26_cx_sqrt_11, S5_3.lp60Cx26_cx_sqrt_inv_11, S5_3.lp60Cx26_cx_sqrt_12, S5_3.lp60Cx26_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S5_3.lp60Cx26_cx_sqrt_eq_zero, S5_3.lp60Cx26_cx_sqrt_one, cx_sin_one, cx_cos_one, S5_3.lp60Cx26_cx_sqrt_2, S5_3.lp60Cx26_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S5_3.lp60Cx26_cx_sqrt_3, S5_3.lp60Cx26_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S5_3.lp60Cx26_cx_sqrt_4, S5_3.lp60Cx26_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S5_3.lp60Cx26_cx_sqrt_5, S5_3.lp60Cx26_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S5_3.lp60Cx26_cx_sqrt_6, S5_3.lp60Cx26_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S5_3.lp60Cx26_cx_sqrt_7, S5_3.lp60Cx26_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S5_3.lp60Cx26_cx_sqrt_8, S5_3.lp60Cx26_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S5_3.lp60Cx26_cx_sqrt_9, S5_3.lp60Cx26_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S5_3.lp60Cx26_cx_sqrt_10, S5_3.lp60Cx26_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S5_3.lp60Cx26_cx_sqrt_11, S5_3.lp60Cx26_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S5_3.lp60Cx26_cx_sqrt_12, S5_3.lp60Cx26_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · intro h
    simp [rule57, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S5_3.lp60Cx26_cx_sqrt_eq_zero, S5_3.lp60Cx26_cx_sqrt_one, S5_3.lp60Cx26_cx_sqrt_2, S5_3.lp60Cx26_cx_sqrt_inv_2, S5_3.lp60Cx26_cx_sqrt_3, S5_3.lp60Cx26_cx_sqrt_inv_3, S5_3.lp60Cx26_cx_sqrt_4, S5_3.lp60Cx26_cx_sqrt_inv_4, S5_3.lp60Cx26_cx_sqrt_5, S5_3.lp60Cx26_cx_sqrt_inv_5, S5_3.lp60Cx26_cx_sqrt_6, S5_3.lp60Cx26_cx_sqrt_inv_6, S5_3.lp60Cx26_cx_sqrt_7, S5_3.lp60Cx26_cx_sqrt_inv_7, S5_3.lp60Cx26_cx_sqrt_8, S5_3.lp60Cx26_cx_sqrt_inv_8, S5_3.lp60Cx26_cx_sqrt_9, S5_3.lp60Cx26_cx_sqrt_inv_9, S5_3.lp60Cx26_cx_sqrt_10, S5_3.lp60Cx26_cx_sqrt_inv_10, S5_3.lp60Cx26_cx_sqrt_11, S5_3.lp60Cx26_cx_sqrt_inv_11, S5_3.lp60Cx26_cx_sqrt_12, S5_3.lp60Cx26_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S5_3.lp60Cx26_cx_sqrt_eq_zero, S5_3.lp60Cx26_cx_sqrt_one, cx_sin_one, cx_cos_one, S5_3.lp60Cx26_cx_sqrt_2, S5_3.lp60Cx26_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S5_3.lp60Cx26_cx_sqrt_3, S5_3.lp60Cx26_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S5_3.lp60Cx26_cx_sqrt_4, S5_3.lp60Cx26_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S5_3.lp60Cx26_cx_sqrt_5, S5_3.lp60Cx26_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S5_3.lp60Cx26_cx_sqrt_6, S5_3.lp60Cx26_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S5_3.lp60Cx26_cx_sqrt_7, S5_3.lp60Cx26_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S5_3.lp60Cx26_cx_sqrt_8, S5_3.lp60Cx26_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S5_3.lp60Cx26_cx_sqrt_9, S5_3.lp60Cx26_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S5_3.lp60Cx26_cx_sqrt_10, S5_3.lp60Cx26_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S5_3.lp60Cx26_cx_sqrt_11, S5_3.lp60Cx26_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S5_3.lp60Cx26_cx_sqrt_12, S5_3.lp60Cx26_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the antiderivative is undefined there (Lean theorem OSR.Lp60Cx26.rubi536r60_counterexample_complex). -/
theorem rule62_counterexample_complex : ¬ rule62.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule62.conditions rule62.body rule62.result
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
  refine not_antiderivHoldsUnder (fun s => if s = "a" then (-2 : ℂ) else if s = "n" then (2 : ℂ) else if s = "p" then (1 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "a" then (-2 : ℂ) else if s = "n" then (2 : ℂ) else if s = "p" then (1 : ℂ) else 0) (1 : ℂ) rule62.body (by simp [rule62, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S5_3.lp60Cx26_cx_sqrt_eq_zero, S5_3.lp60Cx26_cx_sqrt_one, S5_3.lp60Cx26_cx_sqrt_2, S5_3.lp60Cx26_cx_sqrt_inv_2, S5_3.lp60Cx26_cx_sqrt_3, S5_3.lp60Cx26_cx_sqrt_inv_3, S5_3.lp60Cx26_cx_sqrt_4, S5_3.lp60Cx26_cx_sqrt_inv_4, S5_3.lp60Cx26_cx_sqrt_5, S5_3.lp60Cx26_cx_sqrt_inv_5, S5_3.lp60Cx26_cx_sqrt_6, S5_3.lp60Cx26_cx_sqrt_inv_6, S5_3.lp60Cx26_cx_sqrt_7, S5_3.lp60Cx26_cx_sqrt_inv_7, S5_3.lp60Cx26_cx_sqrt_8, S5_3.lp60Cx26_cx_sqrt_inv_8, S5_3.lp60Cx26_cx_sqrt_9, S5_3.lp60Cx26_cx_sqrt_inv_9, S5_3.lp60Cx26_cx_sqrt_10, S5_3.lp60Cx26_cx_sqrt_inv_10, S5_3.lp60Cx26_cx_sqrt_11, S5_3.lp60Cx26_cx_sqrt_inv_11, S5_3.lp60Cx26_cx_sqrt_12, S5_3.lp60Cx26_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S5_3.lp60Cx26_cx_sqrt_eq_zero, S5_3.lp60Cx26_cx_sqrt_one, cx_sin_one, cx_cos_one, S5_3.lp60Cx26_cx_sqrt_2, S5_3.lp60Cx26_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S5_3.lp60Cx26_cx_sqrt_3, S5_3.lp60Cx26_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S5_3.lp60Cx26_cx_sqrt_4, S5_3.lp60Cx26_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S5_3.lp60Cx26_cx_sqrt_5, S5_3.lp60Cx26_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S5_3.lp60Cx26_cx_sqrt_6, S5_3.lp60Cx26_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S5_3.lp60Cx26_cx_sqrt_7, S5_3.lp60Cx26_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S5_3.lp60Cx26_cx_sqrt_8, S5_3.lp60Cx26_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S5_3.lp60Cx26_cx_sqrt_9, S5_3.lp60Cx26_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S5_3.lp60Cx26_cx_sqrt_10, S5_3.lp60Cx26_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S5_3.lp60Cx26_cx_sqrt_11, S5_3.lp60Cx26_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S5_3.lp60Cx26_cx_sqrt_12, S5_3.lp60Cx26_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule62, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S5_3.lp60Cx26_cx_sqrt_eq_zero, S5_3.lp60Cx26_cx_sqrt_one, S5_3.lp60Cx26_cx_sqrt_2, S5_3.lp60Cx26_cx_sqrt_inv_2, S5_3.lp60Cx26_cx_sqrt_3, S5_3.lp60Cx26_cx_sqrt_inv_3, S5_3.lp60Cx26_cx_sqrt_4, S5_3.lp60Cx26_cx_sqrt_inv_4, S5_3.lp60Cx26_cx_sqrt_5, S5_3.lp60Cx26_cx_sqrt_inv_5, S5_3.lp60Cx26_cx_sqrt_6, S5_3.lp60Cx26_cx_sqrt_inv_6, S5_3.lp60Cx26_cx_sqrt_7, S5_3.lp60Cx26_cx_sqrt_inv_7, S5_3.lp60Cx26_cx_sqrt_8, S5_3.lp60Cx26_cx_sqrt_inv_8, S5_3.lp60Cx26_cx_sqrt_9, S5_3.lp60Cx26_cx_sqrt_inv_9, S5_3.lp60Cx26_cx_sqrt_10, S5_3.lp60Cx26_cx_sqrt_inv_10, S5_3.lp60Cx26_cx_sqrt_11, S5_3.lp60Cx26_cx_sqrt_inv_11, S5_3.lp60Cx26_cx_sqrt_12, S5_3.lp60Cx26_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S5_3.lp60Cx26_cx_sqrt_eq_zero, S5_3.lp60Cx26_cx_sqrt_one, cx_sin_one, cx_cos_one, S5_3.lp60Cx26_cx_sqrt_2, S5_3.lp60Cx26_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S5_3.lp60Cx26_cx_sqrt_3, S5_3.lp60Cx26_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S5_3.lp60Cx26_cx_sqrt_4, S5_3.lp60Cx26_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S5_3.lp60Cx26_cx_sqrt_5, S5_3.lp60Cx26_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S5_3.lp60Cx26_cx_sqrt_6, S5_3.lp60Cx26_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S5_3.lp60Cx26_cx_sqrt_7, S5_3.lp60Cx26_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S5_3.lp60Cx26_cx_sqrt_8, S5_3.lp60Cx26_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S5_3.lp60Cx26_cx_sqrt_9, S5_3.lp60Cx26_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S5_3.lp60Cx26_cx_sqrt_10, S5_3.lp60Cx26_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S5_3.lp60Cx26_cx_sqrt_11, S5_3.lp60Cx26_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S5_3.lp60Cx26_cx_sqrt_12, S5_3.lp60Cx26_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done)))) ?_
  · simp [rule62, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S5_3.lp60Cx26_cx_sqrt_eq_zero, S5_3.lp60Cx26_cx_sqrt_one, S5_3.lp60Cx26_cx_sqrt_2, S5_3.lp60Cx26_cx_sqrt_inv_2, S5_3.lp60Cx26_cx_sqrt_3, S5_3.lp60Cx26_cx_sqrt_inv_3, S5_3.lp60Cx26_cx_sqrt_4, S5_3.lp60Cx26_cx_sqrt_inv_4, S5_3.lp60Cx26_cx_sqrt_5, S5_3.lp60Cx26_cx_sqrt_inv_5, S5_3.lp60Cx26_cx_sqrt_6, S5_3.lp60Cx26_cx_sqrt_inv_6, S5_3.lp60Cx26_cx_sqrt_7, S5_3.lp60Cx26_cx_sqrt_inv_7, S5_3.lp60Cx26_cx_sqrt_8, S5_3.lp60Cx26_cx_sqrt_inv_8, S5_3.lp60Cx26_cx_sqrt_9, S5_3.lp60Cx26_cx_sqrt_inv_9, S5_3.lp60Cx26_cx_sqrt_10, S5_3.lp60Cx26_cx_sqrt_inv_10, S5_3.lp60Cx26_cx_sqrt_11, S5_3.lp60Cx26_cx_sqrt_inv_11, S5_3.lp60Cx26_cx_sqrt_12, S5_3.lp60Cx26_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S5_3.lp60Cx26_cx_sqrt_eq_zero, S5_3.lp60Cx26_cx_sqrt_one, cx_sin_one, cx_cos_one, S5_3.lp60Cx26_cx_sqrt_2, S5_3.lp60Cx26_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S5_3.lp60Cx26_cx_sqrt_3, S5_3.lp60Cx26_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S5_3.lp60Cx26_cx_sqrt_4, S5_3.lp60Cx26_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S5_3.lp60Cx26_cx_sqrt_5, S5_3.lp60Cx26_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S5_3.lp60Cx26_cx_sqrt_6, S5_3.lp60Cx26_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S5_3.lp60Cx26_cx_sqrt_7, S5_3.lp60Cx26_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S5_3.lp60Cx26_cx_sqrt_8, S5_3.lp60Cx26_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S5_3.lp60Cx26_cx_sqrt_9, S5_3.lp60Cx26_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S5_3.lp60Cx26_cx_sqrt_10, S5_3.lp60Cx26_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S5_3.lp60Cx26_cx_sqrt_11, S5_3.lp60Cx26_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S5_3.lp60Cx26_cx_sqrt_12, S5_3.lp60Cx26_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · intro h
    simp [rule62, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S5_3.lp60Cx26_cx_sqrt_eq_zero, S5_3.lp60Cx26_cx_sqrt_one, S5_3.lp60Cx26_cx_sqrt_2, S5_3.lp60Cx26_cx_sqrt_inv_2, S5_3.lp60Cx26_cx_sqrt_3, S5_3.lp60Cx26_cx_sqrt_inv_3, S5_3.lp60Cx26_cx_sqrt_4, S5_3.lp60Cx26_cx_sqrt_inv_4, S5_3.lp60Cx26_cx_sqrt_5, S5_3.lp60Cx26_cx_sqrt_inv_5, S5_3.lp60Cx26_cx_sqrt_6, S5_3.lp60Cx26_cx_sqrt_inv_6, S5_3.lp60Cx26_cx_sqrt_7, S5_3.lp60Cx26_cx_sqrt_inv_7, S5_3.lp60Cx26_cx_sqrt_8, S5_3.lp60Cx26_cx_sqrt_inv_8, S5_3.lp60Cx26_cx_sqrt_9, S5_3.lp60Cx26_cx_sqrt_inv_9, S5_3.lp60Cx26_cx_sqrt_10, S5_3.lp60Cx26_cx_sqrt_inv_10, S5_3.lp60Cx26_cx_sqrt_11, S5_3.lp60Cx26_cx_sqrt_inv_11, S5_3.lp60Cx26_cx_sqrt_12, S5_3.lp60Cx26_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S5_3.lp60Cx26_cx_sqrt_eq_zero, S5_3.lp60Cx26_cx_sqrt_one, cx_sin_one, cx_cos_one, S5_3.lp60Cx26_cx_sqrt_2, S5_3.lp60Cx26_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S5_3.lp60Cx26_cx_sqrt_3, S5_3.lp60Cx26_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S5_3.lp60Cx26_cx_sqrt_4, S5_3.lp60Cx26_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S5_3.lp60Cx26_cx_sqrt_5, S5_3.lp60Cx26_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S5_3.lp60Cx26_cx_sqrt_6, S5_3.lp60Cx26_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S5_3.lp60Cx26_cx_sqrt_7, S5_3.lp60Cx26_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S5_3.lp60Cx26_cx_sqrt_8, S5_3.lp60Cx26_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S5_3.lp60Cx26_cx_sqrt_9, S5_3.lp60Cx26_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S5_3.lp60Cx26_cx_sqrt_10, S5_3.lp60Cx26_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S5_3.lp60Cx26_cx_sqrt_11, S5_3.lp60Cx26_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S5_3.lp60Cx26_cx_sqrt_12, S5_3.lp60Cx26_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))

theorem readCast (k : ℤ) : intValue? (k : ℝ) = some k := (intValue?_eq _ _).2 rfl

theorem readMinusOne : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem readTwo : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem readSucc (k : ℤ) : intValue? ((k:ℝ)+1) = some (k+1) :=
  (intValue?_eq _ _).2 (by push_cast; rfl)

theorem readPred (k : ℤ) : intValue? ((k:ℝ)+ -1) = some (k-1) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readCast _root_.OSR.Rubi.S5_3_6.readMinusOne _root_.OSR.Rubi.S5_3_6.readTwo _root_.OSR.Rubi.S5_3_6.readSucc _root_.OSR.Rubi.S5_3_6.readPred

theorem readM2 (k : ℤ) : intValue? ((k:ℝ)+(-2)) = some (k+(-2)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readCast _root_.OSR.Rubi.S5_3_6.readMinusOne _root_.OSR.Rubi.S5_3_6.readTwo _root_.OSR.Rubi.S5_3_6.readSucc _root_.OSR.Rubi.S5_3_6.readPred
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readM2

theorem readP2 (k : ℤ) : intValue? ((k:ℝ)+(2)) = some (k+(2)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readCast _root_.OSR.Rubi.S5_3_6.readMinusOne _root_.OSR.Rubi.S5_3_6.readTwo _root_.OSR.Rubi.S5_3_6.readSucc _root_.OSR.Rubi.S5_3_6.readPred
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readM2
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readP2

theorem readPredminus (k : ℤ) : intValue? ((k:ℝ)+(-1) + -1) = some (k+(-2)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readCast _root_.OSR.Rubi.S5_3_6.readMinusOne _root_.OSR.Rubi.S5_3_6.readTwo _root_.OSR.Rubi.S5_3_6.readSucc _root_.OSR.Rubi.S5_3_6.readPred
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readM2
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readP2
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readPredminus

theorem readPredplus (k : ℤ) : intValue? ((k:ℝ)+(1) + -1) = some (k+(0)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readCast _root_.OSR.Rubi.S5_3_6.readMinusOne _root_.OSR.Rubi.S5_3_6.readTwo _root_.OSR.Rubi.S5_3_6.readSucc _root_.OSR.Rubi.S5_3_6.readPred
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readM2
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readP2
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readPredminus
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readPredplus

theorem readPredtwo (k : ℤ) : intValue? ((k:ℝ)+(2) + -1) = some (k+(1)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readCast _root_.OSR.Rubi.S5_3_6.readMinusOne _root_.OSR.Rubi.S5_3_6.readTwo _root_.OSR.Rubi.S5_3_6.readSucc _root_.OSR.Rubi.S5_3_6.readPred
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readM2
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readP2
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readPredminus
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readPredplus
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readPredtwo

theorem readNegTwo : intValue? (-2:ℝ)=some (-2) := (intValue?_eq _ _).2 (by norm_num)

theorem readOne : intValue? (1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)

theorem readTwoPred : intValue? (2 + -1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readCast _root_.OSR.Rubi.S5_3_6.readMinusOne _root_.OSR.Rubi.S5_3_6.readTwo _root_.OSR.Rubi.S5_3_6.readSucc _root_.OSR.Rubi.S5_3_6.readPred
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readM2
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readP2
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readPredminus
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readPredplus
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readPredtwo
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readNegTwo _root_.OSR.Rubi.S5_3_6.readOne _root_.OSR.Rubi.S5_3_6.readTwoPred

theorem readThree : intValue? (3 : ℝ) = some 3 := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readCast _root_.OSR.Rubi.S5_3_6.readMinusOne _root_.OSR.Rubi.S5_3_6.readTwo _root_.OSR.Rubi.S5_3_6.readSucc _root_.OSR.Rubi.S5_3_6.readPred
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readM2
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readP2
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readPredminus
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readPredplus
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readPredtwo
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readNegTwo _root_.OSR.Rubi.S5_3_6.readOne _root_.OSR.Rubi.S5_3_6.readTwoPred
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readThree

theorem readNegPred : intValue? (-1 + -1 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_5_3_6_r60 with non-degeneracy conditions (numerically checked) -/
def rule62_nondegenerate : CRule where
  id := "integration.rubi_5_3_6_r60_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:60"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))) (.var "a")) (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 3)) (.var "c")) (.pow (.var "n") (.int 2))) (.app2 .add (.pow (.var "n") (.int 2)) (.int 1))) (.int (-1))))
  independent := ["a", "c", "d", "n", "p"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .eq (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.var "p") (.int 1)))) (.int 0),
    .ne (.app2 .add (.pow (.var "n") (.int 2)) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 3)) (.var "c")) (.pow (.var "n") (.int 2))) (.app2 .add (.pow (.var "n") (.int 2)) (.int 1))) (.int 0)]
  priority := 15612
  description := "RUBI 5.3.6 #60"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:60" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#60"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readCast _root_.OSR.Rubi.S5_3_6.readMinusOne _root_.OSR.Rubi.S5_3_6.readTwo _root_.OSR.Rubi.S5_3_6.readSucc _root_.OSR.Rubi.S5_3_6.readPred
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readM2
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readP2
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readPredminus
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readPredplus
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readPredtwo
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readNegTwo _root_.OSR.Rubi.S5_3_6.readOne _root_.OSR.Rubi.S5_3_6.readTwoPred
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readThree
attribute [local simp] _root_.OSR.Rubi.S5_3_6.readNegPred

set_option maxHeartbeats 1400000 in
theorem rule62_nondegenerate_real : rule62_nondegenerate.Holds .real := by
  refine antideriv_open Calc.real rule62_nondegenerate.body rule62_nondegenerate.result ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rule62_nondegenerate, Defined, eval, Interp.real, hp] at hh
  have ep := (intValue?_eq _ _).1 hp
  have g0 := hcs _ List.mem_cons_self
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Cond.Holds, Defined, eval, Interp.real, ep] at g3
  have hDom := hF.self_of_nhds
  invSimp [rule62_nondegenerate, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, NextInv.normalRoot, Real.sqrt_eq_zero', ep] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hP : kp < 0 → env "c"+env "d"*t^2 ≠0 := by assumption
  have ha : env "a" ≠ 0 := by assumption
  have hc : env "c" ≠ 0 := by assumption
  have ht : t ≠ 0 := by assumption
  have hG : env "c"+env "d"*t^2≠0 := by
    rw [g0, show env "c" + env "a"^2*env "c"*t^2 = env "c"*(1+(env "a"*t)^2) by ring]
    exact mul_ne_zero hc (by positivity)
  refine ⟨?_,?_,?_⟩
  all_goals invSimp [rule62_nondegenerate, explicitPart, coefficient, Defined, eval, Ok, d, Expr.varList, Interp.real, Calc.real, NextInv.normalRoot, Real.sqrt_eq_zero', ep]
  case refine_3 =>
    rw [NextInv.shiftPower hP]
    generalize (env "c"+env "d"*t^2)^kp=P
    generalize Real.exp (env "n"*Real.arctan (t⁻¹*(env "a")⁻¹))=E
    have hD : 1+(t⁻¹*(env "a")⁻¹)^2≠0 := by positivity
    have hD' : (env "a")^2*t^2+1≠0 := by positivity
    have pp : (kp:ℝ)=(env "n")^2/2-1 := by linarith only [g1]
    simp only [g0,pp]
    field_simp [*]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_5_3_6_r55 with non-degeneracy conditions (numerically checked) -/
def rule57_nondegenerate : CRule where
  id := "integration.rubi_5_3_6_r55_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:55"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.int (-1))))
  independent := ["a", "c", "d", "n"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.int 0)]
  priority := 15606
  description := "RUBI 5.3.6 #55"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:55" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#55"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = -2, c = 1, d = 4 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi536r55_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule57_counterexample_real : ¬ rule57.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule57.conditions rule57.body rule57.result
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
  refine not_antiderivHoldsUnder (fun s => if s = "a" then (-2 : ℝ) else if s = "c" then (1 : ℝ) else if s = "d" then (4 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule57, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule57, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | norm_num)) ?_
  · simp [rule57, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · intro h
    simp [rule57, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] at h

/-- counterexample: at a = -2, n = 2, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi536r60_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule62_counterexample_real : ¬ rule62.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule62.conditions rule62.body rule62.result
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
  refine not_antiderivHoldsUnder (fun s => if s = "a" then (-2 : ℝ) else if s = "n" then (2 : ℝ) else if s = "p" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule62, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule62, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | norm_num)) ?_
  · simp [rule62, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · intro h
    simp [rule62, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] at h

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule57_nondegenerate_real : rule57_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule57_nondegenerate.conditions rule57_nondegenerate.body
    rule57_nondegenerate.result
  intro env hc t hF
  have hW : env "a" * env "c" * env "n" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.int 0))
      (by simp [rule57_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "d" = env "a" ^ 2 * env "c" := by
    have h := hc (.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")))
      (by simp [rule57_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec211_iv2R] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨ha, hcz⟩, hn⟩ := hW'
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule57_nondegenerate.body →
      w ≠ 0 := by
    intro w h
    simp [rule57_nondegenerate, Defined, eval, Interp.real, Toolkit.integrationRec211_ivm1R, Toolkit.integrationRec211_iv2R] at h
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rule57_nondegenerate, Defined, eval, Interp.real, Toolkit.integrationRec211_ivm1R, ha, hcz, hn, hD w hw]
  · have ht := hD t hF.self_of_nhds
    have hfun : (fun w => eval Interp.real (Function.update env "x" w) rule57_nondegenerate.result) =
        fun w => -Real.exp (env "n" * Real.arctan (env "a" * w)⁻¹) *
          (env "a" * env "c" * env "n")⁻¹ := by
      funext w; simp [rule57_nondegenerate, eval, Interp.real, Toolkit.integrationRec211_ivm1R]
    have hE : eval Interp.real (Function.update env "x" t) rule57_nondegenerate.body =
        Real.exp (env "n" * Real.arctan (env "a" * t)⁻¹) * (env "c" + env "d" * t ^ 2)⁻¹ := by
      simp [rule57_nondegenerate, eval, Interp.real, Toolkit.integrationRec211_ivm1R, Toolkit.integrationRec211_iv2R]
    rw [hfun, hE]
    have hat : env "a" * t ≠ 0 := mul_ne_zero ha ht
    have hA := ((Real.hasDerivAt_arctan' _).comp t
      (((hasDerivAt_id' t).const_mul (env "a")).inv hat)).const_mul (env "n")
    refine ((hA.exp).neg.mul_const _).congr_deriv ?_
    rw [hrel]
    simp only [Function.comp_apply, Pi.inv_apply]
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.6 #60: closed form. -/
theorem rubi536r60Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (fc : FunCalc I) :
    AntiderivHoldsUnderF I P "x" rule62_nondegenerate.conditions
      rule62_nondegenerate.body rule62_nondegenerate.result := by
  intro env hcs t hF
  simp [rule62_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, he2, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  subst he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (a * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (a * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + a ^ 2 * c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬n = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + a ^ 2 * c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (chain (f := fun v => n * I.arctan ((a * v)⁻¹)) (fc.exp _)
    ((chain (f := fun v => (a * v)⁻¹) (atc.arctan _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _))).mul_const _).congr_deriv
    ?_
  have hp1 : P.pow (c + a ^ 2 * c * t ^ 2) (p + 1) = P.pow (c + a ^ 2 * c * t ^ 2) p *
    (c + a ^ 2 * c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 hp1
  generalize P.pow (c + a ^ 2 * c * t ^ 2) (p + 1) = W1 at *
  have hex1 := fc.exp_ne (n * I.arctan ((a * t)⁻¹))
  generalize I.exp (n * I.arctan ((a * t)⁻¹)) = ex1 at *
  generalize P.pow (c + a ^ 2 * c * t ^ 2) p = W2 at *
  generalize I.arctan ((a * t)⁻¹) = z1 at *
  have hfa1 : 1 + (a * t)⁻¹ ^ 2 = (1 + a ^ 2 * t ^ 2) * ((a * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : c + a ^ 2 * c * t ^ 2 = c * (1 + a ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + a ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + a ^ 2 * t ^ 2 = zW at *
  generalize hw1 : n ^ 2 + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule62_nondegenerate_fractional_real : rule62_nondegenerate.HoldsF .real :=
  rubi536r60Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real FunCalc.real

end

end OSR.Rubi.S5_3_6
