module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Rubi.C4.S4_1_0_2.Proofs1
public import OSR.Rubi.C4.S4_1_0_3.Proofs
public import OSR.Rubi.C4.S4_1_10.Stated
public import OSR.Rubi.C4.S4_1_12.Proofs1
public import OSR.Rubi.C4.S4_1_12.Proofs2
public import OSR.Rubi.C4.S4_1_1_1.Proofs1
public import OSR.Rubi.C4.S4_1_1_3.Proofs1
public import OSR.Rubi.C4.S4_1_5.Proofs1
public import OSR.Toolkit.Witnesses.Trigonometric

@[expose] public section
noncomputable section

/-! Checks of rules (sine): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem r4113c18_real_applies : ∃ (env : String → ℝ) (t : ℝ), lp40ElementaryExamples_Admits .real Rubi.S4_1_1_3.rule18 env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.S4_1_1_3.rule18, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.S4_1_1_3.rule18, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

theorem r4131c22_real_applies : ∃ (env : String → ℝ) (t : ℝ), lp40ElementaryExamples_Admits .real Rubi.S4_1_3_1.rule22 env t := by
  let env : String → ℝ := fun s => if s = "c" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.S4_1_3_1.rule22, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.S4_1_3_1.rule22, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem r4110c14_real_applies : ∃ (env : String → ℝ) (t : ℝ), lp40ElementaryExamples_Admits .real Rubi.S4_1_10.rule14 env t := by
  let env : String → ℝ := fun _ => 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.S4_1_10.rule14, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.S4_1_10.rule14, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

theorem r4113c18_complex_applies : ∃ (env : String → ℂ) (t : ℂ), lp40ElementaryExamples_Admits .complex Rubi.S4_1_1_3.rule18 env t := by
  let env : String → ℂ := fun s => if s = "e" then ((Real.pi/4 : ℝ):ℂ) else if s = "f" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.S4_1_1_3.rule18, Cond.Holds, Defined, eval, env, Interp.complex]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.S4_1_1_3.rule18, Defined, eval, env, Interp.complex, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']
    rw [← Complex.ofReal_ofNat 4, ← Complex.ofReal_div, ← Complex.ofReal_cos, ← Complex.ofReal_tan]
    norm_num [Real.cos_pi_div_four, Real.tan_pi_div_four]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one
open OSR OSR.Calculus Filter Topology

theorem r4131c22_complex_applies : ∃ (env : String → ℂ) (t : ℂ), lp40ElementaryExamples_Admits .complex Rubi.S4_1_3_1.rule22 env t := by
  let env : String → ℂ := fun s => if s = "c" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.S4_1_3_1.rule22, Cond.Holds, Defined, eval, env, Interp.complex]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.S4_1_3_1.rule22, Defined, eval, env, Interp.complex, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

theorem r4110c14_complex_applies : ∃ (env : String → ℂ) (t : ℂ), lp40ElementaryExamples_Admits .complex Rubi.S4_1_10.rule14 env t := by
  let env : String → ℂ := fun _ => 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.S4_1_10.rule14, Cond.Holds, Defined, eval, env, Interp.complex]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.S4_1_10.rule14, Defined, eval, env, Interp.complex, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

end

section
open OSR OSR.Calculus Filter Topology

theorem rubi4121r88_counterexample_real : ¬ rubi4121r88.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rubi4121r88.conditions rubi4121r88.body rubi4121r88.result rubi4121r88.integrals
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
  refine not_antiderivRecHolds_integrand (fun s => if s = "a" then (4 : ℝ) else if s = "d" then (-1 : ℝ) else if s = "m" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rubi4121r88, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rubi4121r88, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rubi4121r88, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [rubi4121r88, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

theorem rubi4112r24_counterexample_real : ¬ Rubi.S4_1_1_2.rule24_superseded.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" Rubi.S4_1_1_2.rule24_superseded.conditions Rubi.S4_1_1_2.rule24_superseded.body Rubi.S4_1_1_2.rule24_superseded.result Rubi.S4_1_1_2.rule24_superseded.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then ((1 : ℝ) / 2) else if s = "g" then (3 : ℝ) else if s = "m" then (2 : ℝ) else if s = "p" then (-3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [Rubi.S4_1_1_2.rule24_superseded, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [Rubi.S4_1_1_2.rule24_superseded, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((Rubi.S4_1_1_2.rule24_superseded.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" then ((1 : ℝ) / 2) else if s = "g" then (3 : ℝ) else if s = "m" then (2 : ℝ) else if s = "p" then (-3 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [Rubi.S4_1_1_2.rule24_superseded, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [Rubi.S4_1_1_2.rule24_superseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [Rubi.S4_1_1_2.rule24_superseded, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

theorem rubi4122r3_counterexample_real : ¬ rubi4122r3.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rubi4122r3.conditions rubi4122r3.body rubi4122r3.result rubi4122r3.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then ((-1 : ℝ) / 2) else if s = "b" then ((1 : ℝ) / 2) else if s = "n" then (1 : ℝ) else if s = "p" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rubi4122r3, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rubi4122r3, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rubi4122r3.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" then ((-1 : ℝ) / 2) else if s = "b" then ((1 : ℝ) / 2) else if s = "n" then (1 : ℝ) else if s = "p" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rubi4122r3, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rubi4122r3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rubi4122r3, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

theorem rubi4112r83_counterexample_real : ¬ rubi4112r83.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rubi4112r83.conditions rubi4112r83.body rubi4112r83.result rubi4112r83.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "n" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rubi4112r83, Cond.Holds, Defined, eval, Interp.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rubi4112r83, Defined, eval, Interp.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((rubi4112r83.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rubi4112r83, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rubi4112r83, Defined, eval, Interp.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, recEnv] at h <;> norm_num at h

theorem rubi4112r83_counterexample_complex : ¬ rubi4112r83.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rubi4112r83.conditions rubi4112r83.body rubi4112r83.result rubi4112r83.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "n" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [rubi4112r83, Cond.Holds, Defined, eval, Interp.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rubi4112r83, Defined, eval, Interp.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((rubi4112r83.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rubi4112r83, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rubi4112r83, Defined, eval, Interp.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, recEnv] at h <;> norm_num at h

theorem rubi4112r84_counterexample_real : ¬ rubi4112r84.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rubi4112r84.conditions rubi4112r84.body rubi4112r84.result rubi4112r84.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "n" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rubi4112r84, Cond.Holds, Defined, eval, Interp.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rubi4112r84, Defined, eval, Interp.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((rubi4112r84.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rubi4112r84, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rubi4112r84, Defined, eval, Interp.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, recEnv] at h <;> norm_num at h

theorem rubi4112r84_counterexample_complex : ¬ rubi4112r84.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rubi4112r84.conditions rubi4112r84.body rubi4112r84.result rubi4112r84.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "n" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [rubi4112r84, Cond.Holds, Defined, eval, Interp.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rubi4112r84, Defined, eval, Interp.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((rubi4112r84.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rubi4112r84, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rubi4112r84, Defined, eval, Interp.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, recEnv] at h <;> norm_num at h

end

section
open OSR OSR.Calculus OSR.IntegrationNum1
open Lean.Parser.Tactic

noncomputable def inputRadicand (env : String → ℝ) : ℝ := env "a"+env "b"*Real.sin (env "e"+env "f"*env "x")

theorem finalRadicalDomain_root_ratio {P : ℝ} (h : 0<P) : P*(Real.sqrt P)⁻¹ = Real.sqrt P := by
  have h₂ := Real.sq_sqrt h.le
  field_simp [(Real.sqrt_pos.mpr h).ne']
  nlinarith only [h₂]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi4121r40Nondeg_domain (env : String → ℝ) :
    Defined Interp.real env Rubi.S4_1_2_1.rule40_nondegenerate_proposal.body ↔
      Defined Interp.real env rubi4121r40Nondeg.body ∧ 0 < inputRadicand env := by
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  rnorm [Rubi.S4_1_2_1.rule40_nondegenerate_proposal,rubi4121r40Nondeg,Defined,eval,Interp.real,inputRadicand,im,i2]
  have positive : (0 ≤ inputRadicand env ∧ Real.sqrt (inputRadicand env)≠0) ↔ 0 < inputRadicand env := by
    constructor
    · intro h
      exact Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) h.2.symm)
    · intro h
      exact ⟨h.le,(Real.sqrt_pos.mpr h).ne'⟩
  unfold inputRadicand at positive
  tauto

theorem rubi4121r40Nondeg_same (env : String → ℝ) (h : 0 < inputRadicand env) :
    eval Interp.real env Rubi.S4_1_2_1.rule40_nondegenerate_proposal.body = eval Interp.real env rubi4121r40Nondeg.body := by
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have eqr := finalRadicalDomain_root_ratio h
  unfold inputRadicand at eqr
  rnorm [Rubi.S4_1_2_1.rule40_nondegenerate_proposal,rubi4121r40Nondeg,eval,Interp.real,im,i2,eqr]

theorem rubi4121r42Nondeg_domain (env : String → ℝ) :
    Defined Interp.real env Rubi.S4_1_2_1.rule42_nondegenerate_proposal.body ↔
      Defined Interp.real env rubi4121r42Nondeg.body ∧ 0 < inputRadicand env := by
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  rnorm [Rubi.S4_1_2_1.rule42_nondegenerate_proposal,rubi4121r42Nondeg,Defined,eval,Interp.real,inputRadicand,im,i2]
  have positive : (0 ≤ inputRadicand env ∧ Real.sqrt (inputRadicand env)≠0) ↔ 0 < inputRadicand env := by
    constructor
    · intro h
      exact Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) h.2.symm)
    · intro h
      exact ⟨h.le,(Real.sqrt_pos.mpr h).ne'⟩
  unfold inputRadicand at positive
  tauto

theorem rubi4121r42Nondeg_same (env : String → ℝ) (h : 0 < inputRadicand env) :
    eval Interp.real env Rubi.S4_1_2_1.rule42_nondegenerate_proposal.body = eval Interp.real env rubi4121r42Nondeg.body := by
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have eqr := finalRadicalDomain_root_ratio h
  unfold inputRadicand at eqr
  rnorm [Rubi.S4_1_2_1.rule42_nondegenerate_proposal,rubi4121r42Nondeg,eval,Interp.real,im,i2,eqr]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi4111r16Nondeg_real_admissible : ∃ env : String → ℝ, finalAlgWitness_Admits Interp.real Rubi.S4_1_1_1.rule18_nondegenerate env 0 := by
  let env : String → ℝ := fun k => if k="c" then 0 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [Rubi.S4_1_1_1.rule18_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, i2, im]
  · have hp : ∀ᶠ x in 𝓝 (0:ℝ), 0 < 1 + Real.sin x :=
      (continuous_const.add Real.continuous_sin).continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < 1+Real.sin 0))
    filter_upwards [hp] with x hx
    have sn := (Real.sqrt_pos.mpr hx).ne'
    have nonneg := hx.le
    rnorm [Rubi.S4_1_1_1.rule18_nondegenerate, Defined, eval, Interp.real, env, i2, im, sn, nonneg]

theorem rubi4121r49Nondeg_real_admissible : ∃ env : String → ℝ, finalAlgWitness_Admits Interp.real Rubi.S4_1_2_1.rule49_nondegenerate env 0 := by
  let env : String → ℝ := fun k => if k="c" then 2 else if k="d" ∨ k="e" then 0 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [Rubi.S4_1_2_1.rule49_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, i2, im]
  · have hp : ∀ᶠ x in 𝓝 (0:ℝ), 0 < 1 + Real.sin x :=
      (continuous_const.add Real.continuous_sin).continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < 1+Real.sin 0))
    filter_upwards [hp] with x hx
    have sn := (Real.sqrt_pos.mpr hx).ne'
    have nonneg := hx.le
    rnorm [Rubi.S4_1_2_1.rule49_nondegenerate, Defined, eval, Interp.real, env, i2, im, sn, nonneg]

end

section
open OSR OSR.Calculus Filter Topology

theorem nearSin : ∀ᶠ z in 𝓝 (0:ℝ),0<1+Real.sin z ∧ 0<2+Real.sin z := by
  have h : ContinuousAt Real.sin 0 := Real.continuous_sin.continuousAt
  have h1 := (h.const_add 1) (Ioi_mem_nhds (show 0<1+Real.sin 0 by norm_num))
  have h2 := (h.const_add 2) (Ioi_mem_nhds (show 0<2+Real.sin 0 by norm_num))
  filter_upwards [h1,h2] with z h1 h2 using ⟨h1,h2⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem r4121c45_real_applies : ∃ env t,lp52ElementaryWitnesses_AdmitsNonzero Interp.real Rubi.S4_1_2_1.rule45 env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 2 else if s = "d" then 1 else if s = "e" then 0 else if s = "f" then 0 else if s = "n" then 3 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_1_2_1.rule45,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule45]
  · filter_upwards with z
    norm_num [Rubi.S4_1_2_1.rule45,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule45]
  · norm_num [Rubi.S4_1_2_1.rule45,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule45]

theorem r4121c45Nondeg_real_applies : ∃ env t,lp52ElementaryWitnesses_AdmitsNonzero Interp.real Rubi.S4_1_2_1.rule45_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 2 else if s = "d" then 1 else if s = "e" then 0 else if s = "f" then 1 else if s = "n" then 3 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_1_2_1.rule45,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule45_nondegenerate]
  · filter_upwards [nearSin] with z h
    norm_num [Rubi.S4_1_2_1.rule45,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule45_nondegenerate,h.1,h.2,h.1.le,Real.sqrt_ne_zero'.2 h.1,h.2.ne']
  · norm_num [Rubi.S4_1_2_1.rule45,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule45_nondegenerate]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem r4121c46_real_applies : ∃ env t,lp52ElementaryWitnesses_AdmitsNonzero Interp.real Rubi.S4_1_2_1.rule46 env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 2 else if s = "d" then 1 else if s = "e" then 0 else if s = "f" then 0 else if s = "n" then -2 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_1_2_1.rule46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule46]
  · filter_upwards with z
    norm_num [Rubi.S4_1_2_1.rule46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule46]
  · norm_num [Rubi.S4_1_2_1.rule46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule46]

theorem r4121c46Nondeg_real_applies : ∃ env t,lp52ElementaryWitnesses_AdmitsNonzero Interp.real Rubi.S4_1_2_1.rule46_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "c" then 2 else if s = "d" then 1 else if s = "e" then 0 else if s = "f" then 1 else if s = "n" then -2 else if s = "m" then -2 else if s = "p" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_1_2_1.rule46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule46_nondegenerate]
  · filter_upwards [nearSin] with z h
    norm_num [Rubi.S4_1_2_1.rule46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule46_nondegenerate,h.1,h.2,h.1.le,Real.sqrt_ne_zero'.2 h.1,h.2.ne']
  · norm_num [Rubi.S4_1_2_1.rule46,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec,Rubi.S4_1_2_1.rule46_nondegenerate]

end

section
open OSR OSR.Calculus Filter Topology

/-- Deleting the stationary phase permits the source to meet a cosine zero. -/
def _root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.moving : CRule :=
  { rubi_4_1_2_3_r21 with
    conditions := rubi_4_1_2_3_r21.conditions ++ [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.regular] }

def lp37TrigSineStationary_variablePhase (s : String) : ℝ :=
  if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "f" then 1 else if s = "d" then -1 else 0

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem rubi4123r21_drop_stationary : ¬ (_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.moving.Holds .real) := by
  apply badRec _root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.moving rfl lp37TrigSineStationary_variablePhase (Real.pi / 2)
  · intro j hj
    simp only [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.moving,rubi_4_1_2_3_r21,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    rfl
  · intro g hg
    simp only [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.moving,rubi_4_1_2_3_r21,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> norm_num [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.regular,lp37TrigSineStationary_variablePhase,Cond.Holds,Defined,eval,Interp.real]
  · have near : ∀ᶠ w in 𝓝 (Real.pi/2), 0 < Real.sin w :=
      Real.continuous_sin.continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < Real.sin (Real.pi/2)))
    filter_upwards [near] with w hw
    have hi := Real.sin_le_one w
    have lo := Real.neg_one_le_sin w
    norm_num [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.moving,rubi_4_1_2_3_r21,lp37TrigSineStationary_variablePhase,Defined,eval,Interp.real,Fn.csc,hw.ne']
    constructor <;> linarith
  · intro Φ
    norm_num [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.moving,rubi_4_1_2_3_r21,lp37TrigSineStationary_variablePhase,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,recEnv]

end

section
open OSR OSR.Calculus Filter Topology

def _root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.fixedOnly : CRule :=
  { rubi_4_1_2_3_r21 with
    conditions := rubi_4_1_2_3_r21.conditions ++ [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.stationary] }

noncomputable def lp37TrigSineStationary_constantPole (s : String) : ℝ :=
  if s = "e" then Real.pi / 2 else if s = "a" ∨ s = "b" ∨ s = "c" then 1 else if s = "d" then -1 else 0

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem rubi4123r21_drop_regular : ¬ (_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.fixedOnly.Holds .real) := by
  apply badRec _root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.fixedOnly rfl lp37TrigSineStationary_constantPole 0
  · intro j hj
    simp only [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.fixedOnly,rubi_4_1_2_3_r21,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    rfl
  · intro g hg
    simp only [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.fixedOnly,rubi_4_1_2_3_r21,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> norm_num [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.stationary,lp37TrigSineStationary_constantPole,Cond.Holds,Defined,eval,Interp.real]
  · exact Eventually.of_forall fun w => by
      norm_num [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.fixedOnly,rubi_4_1_2_3_r21,lp37TrigSineStationary_constantPole,Defined,eval,Interp.real,Fn.csc]
  · intro Φ
    norm_num [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.fixedOnly,rubi_4_1_2_3_r21,lp37TrigSineStationary_constantPole,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,recEnv]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 OSR.NextInv Filter Topology
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi4103r2Nondeg_feasible : ∃ ρ t, finalTrigPowersWitness_Feasible Rubi.S4_1_0_3.rule2_nondegenerate ρ t := by
  let env : String → ℝ := fun key => if key="e" then Real.pi/4 else 1
  refine ⟨env,0,?_,?_⟩
  · rn [Rubi.S4_1_0_3.rule2_nondegenerate,Defined,eval,Interp.real,env,Fn.sec,Fn.csc,Cond.Holds]
  · have S : Real.sin (Real.pi/4+(0:ℝ))≠0 := by rw [add_zero,Real.sin_pi_div_four]; positivity
    have C : Real.cos (Real.pi/4+(0:ℝ))≠0 := by rw [add_zero,Real.cos_pi_div_four]; positivity
    have nearS : ∀ᶠ w in 𝓝 (0:ℝ), Real.sin (Real.pi/4+w)≠0 :=
      (show ContinuousAt (fun w => Real.sin (Real.pi/4+w)) 0 by fun_prop).eventually_ne S
    have nearC : ∀ᶠ w in 𝓝 (0:ℝ), Real.cos (Real.pi/4+w)≠0 :=
      (show ContinuousAt (fun w => Real.cos (Real.pi/4+w)) 0 by fun_prop).eventually_ne C
    filter_upwards [nearS,nearC] with w sw cw
    rn [Rubi.S4_1_0_3.rule2_nondegenerate,Defined,eval,Interp.real,env,Fn.sec,Fn.csc,sw,cw]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem r415c16_real_applies : ∃ env t, lp50ElementaryApplicability_AdmitsNonzero Interp.real Rubi.S4_1_5.rule16 env t := by
  let env : String → ℝ := fun s => if s = "c" then 0 else if s = "d" then 0 else if s = "m" then 1 else if s = "n" then -1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_1_5.rule16,Rubi.S4_1_5.rule16,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [Rubi.S4_1_5.rule16,Rubi.S4_1_5.rule16,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [Rubi.S4_1_5.rule16,Rubi.S4_1_5.rule16,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

theorem r415c16_complex_applies : ∃ env t, lp50ElementaryApplicability_AdmitsNonzero Interp.complex Rubi.S4_1_5.rule16 env t := by
  let env : String → ℂ := fun s => if s = "c" then 0 else if s = "d" then 0 else if s = "m" then 1 else if s = "n" then -1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_1_5.rule16,Rubi.S4_1_5.rule16,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [Rubi.S4_1_5.rule16,Rubi.S4_1_5.rule16,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [Rubi.S4_1_5.rule16,Rubi.S4_1_5.rule16,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

def _root_.OSR.Handoff.Next2PriorSamples.Helpers.trigParam : String → ℝ
  | "m" => -1 | "n" => 0 | "e" => 0 | _ => 1

theorem cos_near : ∀ᶠ w in 𝓝 (0:ℝ), Real.cos w ≠ 0 :=
  Real.continuous_cos.continuousAt.eventually_ne (by simp)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "atSample" simpArgs (location)? : tactic
macro_rules
  | `(tactic| atSample [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi4102r15Nondeg_admissible : next2Samples_Admissible Rubi.S4_1_0_2.rule17_nondegenerate _root_.OSR.Handoff.Next2PriorSamples.Helpers.trigParam 0 := by
  have im : intValue? (-1:ℝ) = some (-1:ℤ) := by simpa using intValue_real_intCast (-1)
  have iz : intValue? (0:ℝ) = some (0:ℤ) := by simpa using intValue_real_intCast 0
  constructor
  · intro g hg
    simp only [Rubi.S4_1_0_2.rule17_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> atSample [Cond.Holds, Defined, eval, Interp.real, _root_.OSR.Handoff.Next2PriorSamples.Helpers.trigParam]
  · filter_upwards [cos_near] with w hw
    atSample [Rubi.S4_1_0_2.rule17_nondegenerate, Defined, eval, Interp.real, _root_.OSR.Handoff.Next2PriorSamples.Helpers.trigParam, im, iz, hw, Fn.sec]

theorem rubi4113r1xNondeg_admissible : next2Samples_Admissible Rubi.S4_1_1_3.rule1_nondegenerate _root_.OSR.Handoff.Next2PriorSamples.Helpers.trigParam 0 := by
  have im : intValue? (-1:ℝ) = some (-1:ℤ) := by simpa using intValue_real_intCast (-1)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := by simpa using intValue_real_intCast 1
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := by simpa using intValue_real_intCast 2
  have hs : ∀ᶠ w in 𝓝 (0:ℝ), 1 + Real.sin w ≠ 0 :=
    (continuousAt_const.add Real.continuous_sin.continuousAt).eventually_ne (by simp)
  constructor
  · intro g hg
    simp only [Rubi.S4_1_1_3.rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> atSample [Cond.Holds, Defined, eval, Interp.real, _root_.OSR.Handoff.Next2PriorSamples.Helpers.trigParam, i2]
  · filter_upwards [cos_near, hs] with w hw hsw
    atSample [Rubi.S4_1_1_3.rule1_nondegenerate, Defined, eval, Interp.real, _root_.OSR.Handoff.Next2PriorSamples.Helpers.trigParam, im, i1, hw, hsw]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4102r2real : String → ℝ
  | "n" => 0
  | "e" => 0
  | _ => 1

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem rubi4102r2Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_1_0_2.rule2_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4102r2real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_0_2.rule2_nondegenerate,Rubi.S4_1_0_2.rule2_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_1_0_2.rule2_nondegenerate, Rubi.S4_1_0_2.rule2_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4102r2real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h := Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos (0:ℝ)≠0)
    sampleDomain [Rubi.S4_1_0_2.rule2_nondegenerate, Rubi.S4_1_0_2.rule2_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4102r2real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4102r2complex : String → ℂ
  | "n" => 0
  | "e" => 0
  | _ => 1

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem rubi4102r2Nondeg_complex_admissible : finalExamples_Admits Interp.complex Rubi.S4_1_0_2.rule2_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4102r2complex 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_0_2.rule2_nondegenerate,Rubi.S4_1_0_2.rule2_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_1_0_2.rule2_nondegenerate, Rubi.S4_1_0_2.rule2_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4102r2complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h := Complex.continuous_cos.continuousAt.eventually_ne (by simp : Complex.cos (0:ℂ)≠0)
    sampleDomain [Rubi.S4_1_0_2.rule2_nondegenerate, Rubi.S4_1_0_2.rule2_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4102r2complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]

theorem rubi4112r31yNondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_1_12.rule33_bNondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4112r31yreal 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_12.rule33_bNondegenerate,Rubi.S4_1_12.rule33_bNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_1_12.rule33_bNondegenerate, Rubi.S4_1_12.rule33_bNondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r31yreal, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [Rubi.S4_1_12.rule33_bNondegenerate, Rubi.S4_1_12.rule33_bNondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r31yreal, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4112r31ycomplex : String → ℂ
  | "m" => 0
  | "n" => 2
  | _ => 1

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem rubi4112r31yNondeg_complex_admissible : finalExamples_Admits Interp.complex Rubi.S4_1_12.rule33_bNondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4112r31ycomplex 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_12.rule33_bNondegenerate,Rubi.S4_1_12.rule33_bNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_1_12.rule33_bNondegenerate, Rubi.S4_1_12.rule33_bNondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r31ycomplex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [Rubi.S4_1_12.rule33_bNondegenerate, Rubi.S4_1_12.rule33_bNondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r31ycomplex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4112r32real : String → ℝ
  | "m" => 0
  | "n" => 2
  | _ => 1

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem rubi4112r32Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_1_12.rule34_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4112r32real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_12.rule34_nondegenerate,Rubi.S4_1_12.rule34_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_1_12.rule34_nondegenerate, Rubi.S4_1_12.rule34_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r32real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [Rubi.S4_1_12.rule34_nondegenerate, Rubi.S4_1_12.rule34_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r32real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4112r32complex : String → ℂ
  | "m" => 0
  | "n" => 2
  | _ => 1

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem rubi4112r32Nondeg_complex_admissible : finalExamples_Admits Interp.complex Rubi.S4_1_12.rule34_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4112r32complex 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_12.rule34_nondegenerate,Rubi.S4_1_12.rule34_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_1_12.rule34_nondegenerate, Rubi.S4_1_12.rule34_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r32complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [Rubi.S4_1_12.rule34_nondegenerate, Rubi.S4_1_12.rule34_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r32complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]

theorem rubi4122r1Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_1_2_2.rule1_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4122r1real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_2_2.rule1_nondegenerate,Rubi.S4_1_2_2.rule1_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    rnorm [Cond.Holds,Rubi.S4_1_2_2.rule1_nondegenerate, Rubi.S4_1_2_2.rule1_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4122r1real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [Rubi.S4_1_2_2.rule1_nondegenerate, Rubi.S4_1_2_2.rule1_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4122r1real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4122r1complex : String → ℂ
  | _ => 1

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem rubi4122r1Nondeg_complex_admissible : finalExamples_Admits Interp.complex Rubi.S4_1_2_2.rule1_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4122r1complex 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_2_2.rule1_nondegenerate,Rubi.S4_1_2_2.rule1_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    rnorm [Cond.Holds,Rubi.S4_1_2_2.rule1_nondegenerate, Rubi.S4_1_2_2.rule1_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4122r1complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [Rubi.S4_1_2_2.rule1_nondegenerate, Rubi.S4_1_2_2.rule1_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4122r1complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p415r4real : String → ℝ
  | "a" => 1
  | "b" => 0
  | "c" => 0
  | _ => 1

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem rubi415r4Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_1_5.rule4_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p415r4real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_5.rule4_nondegenerate,Rubi.S4_1_5.rule4_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_1_5.rule4_nondegenerate, Rubi.S4_1_5.rule4_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p415r4real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h := Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos (0:ℝ)≠0)
    sampleDomain [Rubi.S4_1_5.rule4_nondegenerate, Rubi.S4_1_5.rule4_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p415r4real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p415r4complex : String → ℂ
  | "a" => 1
  | "b" => 0
  | "c" => 0
  | _ => 1

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem rubi415r4Nondeg_complex_admissible : finalExamples_Admits Interp.complex Rubi.S4_1_5.rule4_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p415r4complex 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_5.rule4_nondegenerate,Rubi.S4_1_5.rule4_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_1_5.rule4_nondegenerate, Rubi.S4_1_5.rule4_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p415r4complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h := Complex.continuous_cos.continuousAt.eventually_ne (by simp : Complex.cos (0:ℂ)≠0)
    sampleDomain [Rubi.S4_1_5.rule4_nondegenerate, Rubi.S4_1_5.rule4_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p415r4complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4112r11xreal : String → ℝ
  | _ => 1

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem rubi4112r11xNondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_1_12.rule11_xNondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4112r11xreal 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_12.rule11_xNondegenerate,Rubi.S4_1_12.rule11_xNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_1_12.rule11_xNondegenerate, Rubi.S4_1_12.rule11_xNondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r11xreal, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [Rubi.S4_1_12.rule11_xNondegenerate, Rubi.S4_1_12.rule11_xNondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r11xreal, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4112r12real : String → ℝ
  | _ => 1

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem rubi4112r12Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_1_12.rule12_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4112r12real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_12.rule12_nondegenerate,Rubi.S4_1_12.rule12_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_1_12.rule12_nondegenerate, Rubi.S4_1_12.rule12_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r12real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [Rubi.S4_1_12.rule12_nondegenerate, Rubi.S4_1_12.rule12_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r12real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p415r17real : String → ℝ
  | "m" => 0
  | "n" => 0
  | "c" => 0
  | _ => 1

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem rubi415r17Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_1_5.rule17_nondegenerate_proposal _root_.OSR.Handoff.FinalExamples.Helpers.p415r17real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi415r17Nondeg,Rubi.S4_1_5.rule17_nondegenerate_proposal,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,rubi415r17Nondeg, Rubi.S4_1_5.rule17_nondegenerate_proposal, _root_.OSR.Handoff.FinalExamples.Helpers.p415r17real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h := Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos (0:ℝ)≠0)
    sampleDomain [rubi415r17Nondeg, Rubi.S4_1_5.rule17_nondegenerate_proposal, _root_.OSR.Handoff.FinalExamples.Helpers.p415r17real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p415r18real : String → ℝ
  | "m" => 0
  | "n" => 0
  | "c" => Real.pi/2
  | _ => 1

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem rubi415r18Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_1_5.rule18_nondegenerate_proposal _root_.OSR.Handoff.FinalExamples.Helpers.p415r18real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi415r18Nondeg,Rubi.S4_1_5.rule18_nondegenerate_proposal,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,rubi415r18Nondeg, Rubi.S4_1_5.rule18_nondegenerate_proposal, _root_.OSR.Handoff.FinalExamples.Helpers.p415r18real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h : ∀ᶠ w in 𝓝 (0:ℝ), Real.sin (Real.pi/2+w) ≠ 0 :=
      (Real.continuous_sin.continuousAt.comp (continuousAt_const.add continuousAt_id)).eventually_ne (by simp)
    sampleDomain [rubi415r18Nondeg, Rubi.S4_1_5.rule18_nondegenerate_proposal, _root_.OSR.Handoff.FinalExamples.Helpers.p415r18real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem rubi415r17Nondeg_real_original_admissible :
    finalExamples_Admits Interp.real rubi415r17Nondeg _root_.OSR.Handoff.FinalExamples.Helpers.p415r17real 0 := by
  refine ⟨rubi415r17Nondeg_real_admissible.1, ?_⟩
  have iz : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
  sampleDomain [rubi415r17Nondeg,Defined,eval,Interp.real,_root_.OSR.Handoff.FinalExamples.Helpers.p415r17real,iz]

theorem rubi415r18Nondeg_real_original_admissible :
    finalExamples_Admits Interp.real rubi415r18Nondeg _root_.OSR.Handoff.FinalExamples.Helpers.p415r18real 0 := by
  refine ⟨rubi415r18Nondeg_real_admissible.1, ?_⟩
  have iz : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
  sampleDomain [rubi415r18Nondeg,Defined,eval,Interp.real,_root_.OSR.Handoff.FinalExamples.Helpers.p415r18real,iz]

end

end OSR.Toolkit
