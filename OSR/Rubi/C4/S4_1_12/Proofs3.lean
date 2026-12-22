module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Decide
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_12.Lemmas
public import OSR.Rubi.C4.S4_1_12.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_12

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.lp37Reciprocal_readNeg _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_add_two
open OSR OSR.Calculus Filter Topology

theorem rule59_source_real : rule59_source.Holds .real := by
  apply Toolkit.invert rule59_source.body (rule59_source.integrals[0]!).2
  intro env guards w hw
  have gp := guards _ (show rule59_source.conditions[0]! ∈ rule59_source.conditions by simp [rule59_source])
  obtain ⟨kp, hkp⟩ := gp.2
  have ep : env "p" = (kp:ℝ) := (intValue?_eq _ _).1 hkp
  have gn := guards _ (show rule59_source.conditions[2]! ∈ rule59_source.conditions by simp [rule59_source])
  obtain ⟨kn, hkn⟩ := gn.2
  have en : env "n" = (kn:ℝ) := (intValue?_eq _ _).1 hkn
  have gnegative := guards _ (show rule59_source.conditions[3]! ∈ rule59_source.conditions by simp [rule59_source])
  have hn : kn < 0 := by
    have h : env "n" < 0 := by simpa [eval, Interp.real] using gnegative.2.2
    rw [en] at h
    exact_mod_cast h
  have gm := guards _ (show rule59_source.conditions[4]! ∈ rule59_source.conditions by simp [rule59_source])
  obtain ⟨km, hkm⟩ := gm.2
  have em : env "m" = (km:ℝ) := (intValue?_eq _ _).1 hkm
  simp [rule59_source, Defined, eval, Interp.real, ep, en, em, hn] at hw ⊢
  have hw0 : w ≠ 0 := by tauto
  refine ⟨hw0, ?_, ?_⟩
  · simp [hw0, zpow_ne_zero _ hw0]
    exact hw.2.2
  · rw [show -2 + -km = -(km+2) by omega, zpow_neg, inv_inv, zpow_add₀ hw0]
    simp only [zpow_ofNat]
    ring

theorem rule60_source_real : rule60_source.Holds .real := by
  apply Toolkit.invert rule60_source.body (rule60_source.integrals[0]!).2
  intro env guards w hw
  have gp := guards _ (show rule60_source.conditions[0]! ∈ rule60_source.conditions by simp [rule60_source])
  obtain ⟨kp, hkp⟩ := gp.2
  have ep : env "p" = (kp:ℝ) := (intValue?_eq _ _).1 hkp
  have gn := guards _ (show rule60_source.conditions[2]! ∈ rule60_source.conditions by simp [rule60_source])
  obtain ⟨kn, hkn⟩ := gn.2
  have en : env "n" = (kn:ℝ) := (intValue?_eq _ _).1 hkn
  have gnegative := guards _ (show rule60_source.conditions[3]! ∈ rule60_source.conditions by simp [rule60_source])
  have hn : kn < 0 := by
    have h : env "n" < 0 := by simpa [eval, Interp.real] using gnegative.2.2
    rw [en] at h
    exact_mod_cast h
  have gm := guards _ (show rule60_source.conditions[4]! ∈ rule60_source.conditions by simp [rule60_source])
  obtain ⟨km, hkm⟩ := gm.2
  have em : env "m" = (km:ℝ) := (intValue?_eq _ _).1 hkm
  simp [rule60_source, Defined, eval, Interp.real, ep, en, em, hn] at hw ⊢
  have hw0 : w ≠ 0 := by tauto
  refine ⟨hw0, ?_, ?_⟩
  · simp [hw0, zpow_ne_zero _ hw0]
    exact hw.2.2
  · rw [show -2 + -km = -(km+2) by omega, zpow_neg, inv_inv, zpow_add₀ hw0]
    simp only [zpow_ofNat]
    ring

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx15.rubi4112r51_counterexample_complex). -/
theorem rule55_counterexample_complex : ¬ rule55.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule55.conditions rule55.body rule55.result rule55.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" ∨ s = "n" then 1 else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" ∨ s = "n" then 1 else 0) (1 : ℂ) rule55.body (by simp [rule55, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSin_one, Toolkit.complexCos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSin_two, Toolkit.complexCos_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSin_three, Toolkit.complexCos_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSin_four, Toolkit.complexCos_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSin_five, Toolkit.complexCos_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSin_six, Toolkit.complexCos_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSin_seven, Toolkit.complexCos_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSin_eight, Toolkit.complexCos_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSin_nine, Toolkit.complexCos_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSin_ten, Toolkit.complexCos_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSin_eleven, Toolkit.complexCos_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, Toolkit.complexSin_twelve, Toolkit.complexCos_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule55, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSin_one, Toolkit.complexCos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSin_two, Toolkit.complexCos_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSin_three, Toolkit.complexCos_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSin_four, Toolkit.complexCos_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSin_five, Toolkit.complexCos_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSin_six, Toolkit.complexCos_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSin_seven, Toolkit.complexCos_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSin_eight, Toolkit.complexCos_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSin_nine, Toolkit.complexCos_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSin_ten, Toolkit.complexCos_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSin_eleven, Toolkit.complexCos_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, Toolkit.complexSin_twelve, Toolkit.complexCos_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule55.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" ∨ s = "n" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule55, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSin_one, Toolkit.complexCos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSin_two, Toolkit.complexCos_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSin_three, Toolkit.complexCos_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSin_four, Toolkit.complexCos_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSin_five, Toolkit.complexCos_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSin_six, Toolkit.complexCos_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSin_seven, Toolkit.complexCos_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSin_eight, Toolkit.complexCos_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSin_nine, Toolkit.complexCos_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSin_ten, Toolkit.complexCos_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSin_eleven, Toolkit.complexCos_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, Toolkit.complexSin_twelve, Toolkit.complexCos_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule55, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule55, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSin_one, Toolkit.complexCos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSin_two, Toolkit.complexCos_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSin_three, Toolkit.complexCos_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSin_four, Toolkit.complexCos_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSin_five, Toolkit.complexCos_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSin_six, Toolkit.complexCos_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSin_seven, Toolkit.complexCos_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSin_eight, Toolkit.complexCos_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSin_nine, Toolkit.complexCos_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSin_ten, Toolkit.complexCos_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSin_eleven, Toolkit.complexCos_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, Toolkit.complexSin_twelve, Toolkit.complexCos_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_12_r51 with non-degeneracy conditions (numerically checked) -/
def rule55_nondegenerate : CRule where
  id := "integration.rubi_4_1_12_r51_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:51"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 2)) (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 10601
  description := "RUBI 4.1.12 #51"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:51" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#51"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule55_nondegenerate_real : rule55_nondegenerate.Holds .real := by
  refine antiderivRec_open Calc.real rule55_nondegenerate.body (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1))))) (rule55_nondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .add (.var "p") (.int 2)) (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule55_nondegenerate, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule55_nondegenerate, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rule55_nondegenerate, Interp.real, Defined, eval, hp] at h
  have ep := (intValue?_eq _ _).mp hp
  have idx0 : intValue? ((((p:ℝ) + 1) + -1) : ℝ) = some (p) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx1 : intValue? ((((p:ℝ) + 2) + -1) : ℝ) = some (p + 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((p:ℝ) + 1) : ℝ) = some (p + 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx4 : intValue? (((p:ℝ) + 2) : ℝ) = some (p + 2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx5 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx6 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx7 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx8 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx9 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx10 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx12 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx13 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx14 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx15 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  have guard0 := hcs (rule55_nondegenerate.conditions[0]!) (by simp [rule55_nondegenerate])
  norm_num [rule55_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard0
  have guard1 := hcs (rule55_nondegenerate.conditions[1]!) (by simp [rule55_nondegenerate])
  norm_num [rule55_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard1
  have bound1 : p < -1 := by exact_mod_cast guard1
  have guard2 := hcs (rule55_nondegenerate.conditions[2]!) (by simp [rule55_nondegenerate])
  norm_num [rule55_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard2
  have guard3 := hcs (rule55_nondegenerate.conditions[3]!) (by simp [rule55_nondegenerate])
  norm_num [rule55_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard3
  have hmrel : m = 2*n-1 := by
    have h : m + -(2*n) + 1 = 0 := by exact_mod_cast guard0
    omega
  have h0 := hF.self_of_nhds
  norm_num [rule55_nondegenerate, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule55_nondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15]
  all_goals try solve | grind -ring (splits := 5)
  have dom1 : (Real.sin (env "a" + (env "b" * (t^n)))) ≠ 0 ∨ 0 ≤ p := by grind -ring
  have power1_1 : (Real.sin (env "a" + (env "b" * (t^n))))^(p + (1)) = (Real.sin (env "a" + (env "b" * (t^n))))^p * (Real.sin (env "a" + (env "b" * (t^n))))^1 := by
    convert TrigPower.shift (Real.sin (env "a" + (env "b" * (t^n)))) p 1 dom1 using 2
  have power1_2 : (Real.sin (env "a" + (env "b" * (t^n))))^(p + (2)) = (Real.sin (env "a" + (env "b" * (t^n))))^p * (Real.sin (env "a" + (env "b" * (t^n))))^2 := by
    convert TrigPower.shift (Real.sin (env "a" + (env "b" * (t^n)))) p 2 dom1 using 2
  try simp only [power1_1, power1_2]
  generalize (Real.sin (env "a" + (env "b" * (t^n))))^p = W1
  have powers : t^m = t^(n + -1)*t^n := by
    rw [hmrel]
    by_cases z : t = 0
    · subst t
      by_cases nz : n = 0
      · simp [nz]
      · simp [zero_zpow _ nz, zero_zpow _ (show 2*n-1 ≠ 0 by omega)]
    · rw [← zpow_add₀ z]
      congr 1
      omega
  rw [powers]
  have circle := Real.sin_sq_add_cos_sq (env "a" + (env "b" * (t^n)))
  generalize Real.sin (env "a" + (env "b" * (t^n))) = S at *
  generalize Real.cos (env "a" + (env "b" * (t^n))) = C at *
  field_simp [*]
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

def rule56_nondegenerate : CRule where
  id := "integration.rubi_4_1_12_r52_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:52"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.var "n"))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 2)) (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 3940
  description := "RUBI 4.1.12 #52"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:52" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#52"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule56_nondegenerate_real : rule56_nondegenerate.Holds .real := by
  refine antiderivRec_open Calc.real rule56_nondegenerate.body (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.var "n"))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1))))) (rule56_nondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .add (.var "p") (.int 2)) (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule56_nondegenerate, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule56_nondegenerate, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rule56_nondegenerate, Interp.real, Defined, eval, hp] at h
  have ep := (intValue?_eq _ _).mp hp
  have idx0 : intValue? ((((p:ℝ) + 1) + -1) : ℝ) = some (p) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx1 : intValue? ((((p:ℝ) + 2) + -1) : ℝ) = some (p + 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((p:ℝ) + 1) : ℝ) = some (p + 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx4 : intValue? (((p:ℝ) + 2) : ℝ) = some (p + 2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx5 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx6 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx7 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx8 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx9 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq _ _).mpr (by ring)
  have idx10 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx12 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx13 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx14 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  have idx15 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  have guard0 := hcs (rule56_nondegenerate.conditions[0]!) (by simp [rule56_nondegenerate])
  norm_num [rule56_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard0
  have guard1 := hcs (rule56_nondegenerate.conditions[1]!) (by simp [rule56_nondegenerate])
  norm_num [rule56_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard1
  have bound1 : p < -1 := by exact_mod_cast guard1
  have guard2 := hcs (rule56_nondegenerate.conditions[2]!) (by simp [rule56_nondegenerate])
  norm_num [rule56_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard2
  have guard3 := hcs (rule56_nondegenerate.conditions[3]!) (by simp [rule56_nondegenerate])
  norm_num [rule56_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard3
  have hmrel : m = 2*n-1 := by
    have h : m + -(2*n) + 1 = 0 := by exact_mod_cast guard0
    omega
  have h0 := hF.self_of_nhds
  norm_num [rule56_nondegenerate, Defined, eval, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule56_nondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15]
  all_goals try solve | grind -ring (splits := 5)
  have dom1 : (Real.cos (env "a" + (env "b" * (t^n)))) ≠ 0 ∨ 0 ≤ p := by grind -ring
  have power1_1 : (Real.cos (env "a" + (env "b" * (t^n))))^(p + (1)) = (Real.cos (env "a" + (env "b" * (t^n))))^p * (Real.cos (env "a" + (env "b" * (t^n))))^1 := by
    convert TrigPower.shift (Real.cos (env "a" + (env "b" * (t^n)))) p 1 dom1 using 2
  have power1_2 : (Real.cos (env "a" + (env "b" * (t^n))))^(p + (2)) = (Real.cos (env "a" + (env "b" * (t^n))))^p * (Real.cos (env "a" + (env "b" * (t^n))))^2 := by
    convert TrigPower.shift (Real.cos (env "a" + (env "b" * (t^n)))) p 2 dom1 using 2
  try simp only [power1_1, power1_2]
  generalize (Real.cos (env "a" + (env "b" * (t^n))))^p = W1
  have powers : t^m = t^(n + -1)*t^n := by
    rw [hmrel]
    by_cases z : t = 0
    · subst t
      by_cases nz : n = 0
      · simp [nz]
      · simp [zero_zpow _ nz, zero_zpow _ (show 2*n-1 ≠ 0 by omega)]
    · rw [← zpow_add₀ z]
      congr 1
      omega
  rw [powers]
  have circle := Real.sin_sq_add_cos_sq (env "a" + (env "b" * (t^n)))
  generalize Real.sin (env "a" + (env "b" * (t^n))) = S at *
  generalize Real.cos (env "a" + (env "b" * (t^n))) = C at *
  field_simp [*]
  grind (splits := 0)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi_4_1_12_r53 with the non-degeneracy conditions of its result -/
def rule57_nondegenerate : CRule where
  id := "integration.rubi_4_1_12_r53_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 2)) (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))), ("I2", .app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.gt (.int (-1)) (.var "p"), .ne (.var "p") (.int (-2)), .int (.var "n"), .gt (.var "n") (.int 0), .int (.var "m"), .gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)]
  priority := 9183
  description := "rubi_4_1_12_r53 with the non-degeneracy conditions of its result"
  provenance := Helpers.integrationRec100_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:53" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#53"

/-- rubi_4_1_12_r54 with the non-degeneracy conditions of its result -/
def rule58_nondegenerate : CRule where
  id := "integration.rubi_4_1_12_r54_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 2)) (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))), ("I2", .app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.gt (.int (-1)) (.var "p"), .ne (.var "p") (.int (-2)), .int (.var "n"), .gt (.var "n") (.int 0), .int (.var "m"), .gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)]
  priority := 9184
  description := "rubi_4_1_12_r54 with the non-degeneracy conditions of its result"
  provenance := Helpers.integrationRec100_migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:54" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#54"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi4112r53Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u)
    (hp : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    AntiderivRecHolds I "x" rule57_nondegenerate.conditions rule57_nondegenerate.body rule57_nondegenerate.result rule57_nondegenerate.integrals := by
  intro env hc t hF
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule57_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hA0
  have hA1 := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0)) (by simp [rule57_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hA1
  have hA2 := hc (.ne (.app2 .add (.var "p") (.int 1)) (.int 0)) (by simp [rule57_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hA2
  have gp := hc (.gt (.int (-1)) (.var "p")) (by simp [rule57_nondegenerate])
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rule57_nondegenerate])
  have gm := hc (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rule57_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule57_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rule57_nondegenerate, Defined, eval, hk_m, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rule57_nondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hqq : q < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at gp
    rw [h_p] at gp
    exact ord _ _ (by simpa using gp)
  have hj : 0 < j := by
    simp only [Cond.Holds, Defined, eval, true_and] at gn
    rw [h_n] at gn
    exact ord _ _ (by simpa using gn)
  have hk : 2 * j - 1 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at gm
    rw [h_n, h_m] at gm
    have := ord (2 * j - 1) k (by push_cast; simpa [sub_eq_add_neg] using gm)
    exact this
  have hq22 : q ≠ -2 := by
    have h := hc (.ne (.var "p") (.int (-2))) (by simp [rule57_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h; intro h0; apply h; rw [h_p, h0]; simp
  have hq0 : q < 0 := by omega
  have hq1 : q + 1 < 0 := by omega
  have hq2 : q + 2 < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hj0 : ¬ j < 0 := by omega
  have hkj : ¬ k - 2 * j < 0 := by omega
  have hkj1 : ¬ k - 2 * j + 1 < 0 := by omega
  have hkj2 : ¬ k - j + 1 < 0 := by omega
  have ea : I.toInt? (env "m" + -1 * 2 * env "n" + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ea' : I.toInt? (env "m" + -(2 * env "n") + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have eb : I.toInt? (env "m" + -1 * env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have eb' : I.toInt? (env "m" + -env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ec : I.toInt? (env "m" + -1 * 2 * env "n") = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ec' : I.toInt? (env "m" + -(2 * env "n")) = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2 : I.toInt? (env "p" + -1 * 2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2' : I.toInt? (env "p" + -2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have eq1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have eq2 : I.toInt? (env "p" + 2) = some (q + 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule57_nondegenerate.body → (q < 0 → I.sin (env "a" + env "b" * w ^ j) ≠ 0) := by
    intro w h
    simp [rule57_nondegenerate, Defined, eval, hk_m, hk_n, hk_p, hk0, hj0] at h
    first | exact h | exact fun h' => h h' | tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule57_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hM := hBody w hw
      simp [Defined, eval, hk_m, hk_n, hk_p, ea, ea', eb, eb', ec, ec', ep1, ep1', ep2, ep2', eq1, eq2, hk0, hj0, hkj, hkj1, hkj2, hq0, hq1, hq2]
      first | done | exact hM hq0 | exact fun h => hM (by omega) | exact ⟨hM hq0, hM hq0⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hM := hBody w hw
    simp [rule57_nondegenerate, Defined, eval, recEnv, hk_m, hk_n, hk_p, ea, ea', eb, eb', ec, ec', ep1, ep1', ep2, ep2', eq1, eq2, hk0, hj0, hkj, hkj1, hkj2, hq0, hq1, hq2, Toolkit.toInt_neg_one, Toolkit.toInt_two, hA0, hA1, hA2]
    first | done | exact hM hq0 | exact ⟨hM hq0, hM hq0⟩ | exact fun h => hM (by omega) | exact ⟨fun h => hM (by omega), fun h => hM (by omega)⟩ | (trace_state; sorry)
  · simp only [rule57_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hM0' := hBody t hF.self_of_nhds
    have hM0 : I.sin (env "a" + env "b" * t ^ j) ≠ 0 := hM0' hq0
    have hΦ1' : HasDerivAt (Φ "I1") (t ^ k * I.sin (env "a" + env "b" * t ^ j) ^ (q + 2)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, hk_p, ep2, ep2', eq2, ec, ec']
    have hΦ2' : HasDerivAt (Φ "I2") (t ^ (k - 2 * j) * I.sin (env "a" + env "b" * t ^ j) ^ (q + 2)) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, hk_p, ep2, ep2', eq2, ec, ec']
    have hEF : eval I (Function.update env "x" t) rule57_nondegenerate.body = t ^ k * I.sin (env "a" + env "b" * t ^ j) ^ q := by
      simp [rule57_nondegenerate, eval, hk_m, hk_n, hk_p]
    set W2 := (env "b" ^ 2 * env "n" ^ 2 * (env "p" + 1) * (env "p" + 2))⁻¹ with hW2_def
    set W1 := (env "b" * env "n" * (env "p" + 1))⁻¹ with hW1_def
    set Pv := ((env "p" + 1))⁻¹ with hPv_def
    have hU2 : (env "b" ^ 2 * env "n" ^ 2 * (env "p" + 1) * (env "p" + 2)) * W2 = 1 := by rw [hW2_def]; exact mul_inv_cancel₀ (by simp_all)
    have hW1e : W1 = env "b" * env "n" * (env "p" + 2) * W2 := by
      rw [hW1_def, hW2_def]
      simp only [h_n, h_p] at hA0 hA1 hA2 ⊢
      casesm* _ ∧ _
      first | (field_simp; done) | (field_simp; ring)
    have hPve : Pv = env "b" ^ 2 * env "n" ^ 2 * (env "p" + 2) * W2 := by
      rw [hPv_def, hW2_def]
      simp only [h_n, h_p] at hA0 hA1 hA2 ⊢
      casesm* _ ∧ _
      first | (field_simp; done) | (field_simp; ring)
    have hfun : (fun w => eval I (recEnv env (rule57_nondegenerate.integrals.map (·.1)) Φ "x" w) rule57_nondegenerate.result) =
        fun w => 1 * w ^ (k - j + 1) * I.cos (env "a" + env "b" * w ^ j) * I.sin (env "a" + env "b" * w ^ j) ^ (q + 1) * W1 + -1 * (env "m" + -1 * env "n" + 1) * w ^ (k - 2 * j + 1) * I.sin (env "a" + env "b" * w ^ j) ^ (q + 2) * W2 + (env "p" + 2) * Pv * Φ "I1" w + (env "m" + -1 * env "n" + 1) * (env "m" + -1 * 2 * env "n" + 1) * W2 * Φ "I2" w := by
      funext w
      simp [rule57_nondegenerate, eval, recEnv, hk_m, hk_n, hk_p, ea, ea', eb, eb', ep1, ep1', eq1, eq2, Toolkit.toInt_neg_one, Toolkit.toInt_two, hW2_def, hW1_def, hPv_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hin : HasDerivAt (fun w => (env "a" + env "b" * w ^ j)) (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t (Or.inr (by omega))).const_mul _).const_add _
    have hMd := HasDerivAt.comp t (hs _) hin
    have hNd := HasDerivAt.comp t (hcs _) hin
    have hX1 := hasDerivAt_zpow (k - 2 * j + 1) t (Or.inr (by omega))
    have hX2 := hasDerivAt_zpow (k - j + 1) t (Or.inr (by omega))
    have hMq1 := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ (Or.inl hM0)) hMd
    have hMq2 := HasDerivAt.comp t (hasDerivAt_zpow (q + 2) _ (Or.inl hM0)) hMd
    refine (((((((hX2.const_mul (1)).mul hNd).mul hMq1).mul_const W1).add (((hX1.const_mul _).mul hMq2).mul_const W2)).add
      (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [show q + 2 - 1 = q + 1 by ring]
    have rM1 : I.sin (env "a" + env "b" * t ^ j) ^ (q + 1) = I.sin (env "a" + env "b" * t ^ j) ^ q * I.sin (env "a" + env "b" * t ^ j) := zpow_add_one₀ hM0 q
    have rM2 : I.sin (env "a" + env "b" * t ^ j) ^ (q + 2) = I.sin (env "a" + env "b" * t ^ j) ^ q * I.sin (env "a" + env "b" * t ^ j) * I.sin (env "a" + env "b" * t ^ j) := by
      rw [show q + 2 = q + 1 + 1 by ring, zpow_add_one₀ hM0, zpow_add_one₀ hM0]
    rw [rM2, rM1]
    generalize I.sin (env "a" + env "b" * t ^ j) ^ q = Rm
    have za : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → t ^ (a + b) = t ^ a * t ^ b := by
      intro a b ha hb
      lift a to ℕ using ha
      lift b to ℕ using hb
      rw [← Nat.cast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
    have r1 : t ^ (k - 2 * j + 1) = t ^ (k - 2 * j) * t := Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))
    have r2 : t ^ (k - j) = t ^ (k - 2 * j) * t ^ j := by
      rw [← za _ _ (by omega) (by omega)]; congr 1; ring
    have r3 : t ^ (k - j + 1) = t ^ (k - 2 * j) * t ^ j * t := by
      rw [Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), r2]
    have r4 : t ^ k = t ^ (k - 2 * j) * t ^ j * t ^ j := by
      rw [← za _ _ (by omega) (by omega), ← za _ _ (by omega) (by omega)]; congr 1; ring
    have k1 : t ^ (j - 1) * t = t ^ j := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [r4, r3, r1, r2]
    have hpt := hp (env "a" + env "b" * t ^ j)
    generalize I.sin (env "a" + env "b" * t ^ j) = S at hpt ⊢
    generalize I.cos (env "a" + env "b" * t ^ j) = C at hpt ⊢
    generalize t ^ (k - 2 * j) = P0
    generalize t ^ (j - 1) = N1 at k1 ⊢
    generalize t ^ j = Xn at k1 ⊢
    rw [hW1e, hPve]
    clear_value W2 W1 Pv
    simp only [h_m, h_n, h_p] at hU2 ⊢
    push_cast
    linear_combination (C^2*N1*P0*Rm*Xn*t + P0*Rm*S^2*Xn^2) * hU2 + (N1*P0*Rm*Xn*t) * hpt + (-C*P0*Rm*S*W2*env "b"*(k : 𝕜)*(j : 𝕜)*(q : 𝕜) - 2*C*P0*Rm*S*W2*env "b"*(k : 𝕜)*(j : 𝕜) + C*P0*Rm*S*W2*env "b"*(j : 𝕜)^2*(q : 𝕜) + 2*C*P0*Rm*S*W2*env "b"*(j : 𝕜)^2 - C*P0*Rm*S*W2*env "b"*(j : 𝕜)*(q : 𝕜) - 2*C*P0*Rm*S*W2*env "b"*(j : 𝕜) - P0*Rm*S^2*W2*Xn*env "b"^2*(j : 𝕜)^2*(q : 𝕜) - 2*P0*Rm*S^2*W2*Xn*env "b"^2*(j : 𝕜)^2 - P0*Rm*S^2*Xn + P0*Rm*Xn) * k1

theorem rubi4112r54Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u)
    (hp : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    AntiderivRecHolds I "x" rule58_nondegenerate.conditions rule58_nondegenerate.body rule58_nondegenerate.result rule58_nondegenerate.integrals := by
  intro env hc t hF
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule58_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hA0
  have hA1 := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0)) (by simp [rule58_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hA1
  have hA2 := hc (.ne (.app2 .add (.var "p") (.int 1)) (.int 0)) (by simp [rule58_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hA2
  have gp := hc (.gt (.int (-1)) (.var "p")) (by simp [rule58_nondegenerate])
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rule58_nondegenerate])
  have gm := hc (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rule58_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule58_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rule58_nondegenerate, Defined, eval, hk_m, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rule58_nondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hqq : q < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at gp
    rw [h_p] at gp
    exact ord _ _ (by simpa using gp)
  have hj : 0 < j := by
    simp only [Cond.Holds, Defined, eval, true_and] at gn
    rw [h_n] at gn
    exact ord _ _ (by simpa using gn)
  have hk : 2 * j - 1 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at gm
    rw [h_n, h_m] at gm
    have := ord (2 * j - 1) k (by push_cast; simpa [sub_eq_add_neg] using gm)
    exact this
  have hq22 : q ≠ -2 := by
    have h := hc (.ne (.var "p") (.int (-2))) (by simp [rule58_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h; intro h0; apply h; rw [h_p, h0]; simp
  have hq0 : q < 0 := by omega
  have hq1 : q + 1 < 0 := by omega
  have hq2 : q + 2 < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hj0 : ¬ j < 0 := by omega
  have hkj : ¬ k - 2 * j < 0 := by omega
  have hkj1 : ¬ k - 2 * j + 1 < 0 := by omega
  have hkj2 : ¬ k - j + 1 < 0 := by omega
  have ea : I.toInt? (env "m" + -1 * 2 * env "n" + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ea' : I.toInt? (env "m" + -(2 * env "n") + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have eb : I.toInt? (env "m" + -1 * env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have eb' : I.toInt? (env "m" + -env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ec : I.toInt? (env "m" + -1 * 2 * env "n") = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ec' : I.toInt? (env "m" + -(2 * env "n")) = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2 : I.toInt? (env "p" + -1 * 2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2' : I.toInt? (env "p" + -2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have eq1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have eq2 : I.toInt? (env "p" + 2) = some (q + 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule58_nondegenerate.body → (q < 0 → I.cos (env "a" + env "b" * w ^ j) ≠ 0) := by
    intro w h
    simp [rule58_nondegenerate, Defined, eval, hk_m, hk_n, hk_p, hk0, hj0] at h
    first | exact h | exact fun h' => h h' | tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule58_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hM := hBody w hw
      simp [Defined, eval, hk_m, hk_n, hk_p, ea, ea', eb, eb', ec, ec', ep1, ep1', ep2, ep2', eq1, eq2, hk0, hj0, hkj, hkj1, hkj2, hq0, hq1, hq2]
      first | done | exact hM hq0 | exact fun h => hM (by omega) | exact ⟨hM hq0, hM hq0⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hM := hBody w hw
    simp [rule58_nondegenerate, Defined, eval, recEnv, hk_m, hk_n, hk_p, ea, ea', eb, eb', ec, ec', ep1, ep1', ep2, ep2', eq1, eq2, hk0, hj0, hkj, hkj1, hkj2, hq0, hq1, hq2, Toolkit.toInt_neg_one, Toolkit.toInt_two, hA0, hA1, hA2]
    first | done | exact hM hq0 | exact ⟨hM hq0, hM hq0⟩ | exact fun h => hM (by omega) | exact ⟨fun h => hM (by omega), fun h => hM (by omega)⟩ | (trace_state; sorry)
  · simp only [rule58_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hM0' := hBody t hF.self_of_nhds
    have hM0 : I.cos (env "a" + env "b" * t ^ j) ≠ 0 := hM0' hq0
    have hΦ1' : HasDerivAt (Φ "I1") (t ^ k * I.cos (env "a" + env "b" * t ^ j) ^ (q + 2)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, hk_p, ep2, ep2', eq2, ec, ec']
    have hΦ2' : HasDerivAt (Φ "I2") (t ^ (k - 2 * j) * I.cos (env "a" + env "b" * t ^ j) ^ (q + 2)) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, hk_p, ep2, ep2', eq2, ec, ec']
    have hEF : eval I (Function.update env "x" t) rule58_nondegenerate.body = t ^ k * I.cos (env "a" + env "b" * t ^ j) ^ q := by
      simp [rule58_nondegenerate, eval, hk_m, hk_n, hk_p]
    set W2 := (env "b" ^ 2 * env "n" ^ 2 * (env "p" + 1) * (env "p" + 2))⁻¹ with hW2_def
    set W1 := (env "b" * env "n" * (env "p" + 1))⁻¹ with hW1_def
    set Pv := ((env "p" + 1))⁻¹ with hPv_def
    have hU2 : (env "b" ^ 2 * env "n" ^ 2 * (env "p" + 1) * (env "p" + 2)) * W2 = 1 := by rw [hW2_def]; exact mul_inv_cancel₀ (by simp_all)
    have hW1e : W1 = env "b" * env "n" * (env "p" + 2) * W2 := by
      rw [hW1_def, hW2_def]
      simp only [h_n, h_p] at hA0 hA1 hA2 ⊢
      casesm* _ ∧ _
      first | (field_simp; done) | (field_simp; ring)
    have hPve : Pv = env "b" ^ 2 * env "n" ^ 2 * (env "p" + 2) * W2 := by
      rw [hPv_def, hW2_def]
      simp only [h_n, h_p] at hA0 hA1 hA2 ⊢
      casesm* _ ∧ _
      first | (field_simp; done) | (field_simp; ring)
    have hfun : (fun w => eval I (recEnv env (rule58_nondegenerate.integrals.map (·.1)) Φ "x" w) rule58_nondegenerate.result) =
        fun w => -1 * w ^ (k - j + 1) * I.sin (env "a" + env "b" * w ^ j) * I.cos (env "a" + env "b" * w ^ j) ^ (q + 1) * W1 + -1 * (env "m" + -1 * env "n" + 1) * w ^ (k - 2 * j + 1) * I.cos (env "a" + env "b" * w ^ j) ^ (q + 2) * W2 + (env "p" + 2) * Pv * Φ "I1" w + (env "m" + -1 * env "n" + 1) * (env "m" + -1 * 2 * env "n" + 1) * W2 * Φ "I2" w := by
      funext w
      simp [rule58_nondegenerate, eval, recEnv, hk_m, hk_n, hk_p, ea, ea', eb, eb', ep1, ep1', eq1, eq2, Toolkit.toInt_neg_one, Toolkit.toInt_two, hW2_def, hW1_def, hPv_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hin : HasDerivAt (fun w => (env "a" + env "b" * w ^ j)) (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t (Or.inr (by omega))).const_mul _).const_add _
    have hMd := HasDerivAt.comp t (hcs _) hin
    have hNd := HasDerivAt.comp t (hs _) hin
    have hX1 := hasDerivAt_zpow (k - 2 * j + 1) t (Or.inr (by omega))
    have hX2 := hasDerivAt_zpow (k - j + 1) t (Or.inr (by omega))
    have hMq1 := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ (Or.inl hM0)) hMd
    have hMq2 := HasDerivAt.comp t (hasDerivAt_zpow (q + 2) _ (Or.inl hM0)) hMd
    refine (((((((hX2.const_mul (-1)).mul hNd).mul hMq1).mul_const W1).add (((hX1.const_mul _).mul hMq2).mul_const W2)).add
      (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [show q + 2 - 1 = q + 1 by ring]
    have rM1 : I.cos (env "a" + env "b" * t ^ j) ^ (q + 1) = I.cos (env "a" + env "b" * t ^ j) ^ q * I.cos (env "a" + env "b" * t ^ j) := zpow_add_one₀ hM0 q
    have rM2 : I.cos (env "a" + env "b" * t ^ j) ^ (q + 2) = I.cos (env "a" + env "b" * t ^ j) ^ q * I.cos (env "a" + env "b" * t ^ j) * I.cos (env "a" + env "b" * t ^ j) := by
      rw [show q + 2 = q + 1 + 1 by ring, zpow_add_one₀ hM0, zpow_add_one₀ hM0]
    rw [rM2, rM1]
    generalize I.cos (env "a" + env "b" * t ^ j) ^ q = Rm
    have za : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → t ^ (a + b) = t ^ a * t ^ b := by
      intro a b ha hb
      lift a to ℕ using ha
      lift b to ℕ using hb
      rw [← Nat.cast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
    have r1 : t ^ (k - 2 * j + 1) = t ^ (k - 2 * j) * t := Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))
    have r2 : t ^ (k - j) = t ^ (k - 2 * j) * t ^ j := by
      rw [← za _ _ (by omega) (by omega)]; congr 1; ring
    have r3 : t ^ (k - j + 1) = t ^ (k - 2 * j) * t ^ j * t := by
      rw [Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), r2]
    have r4 : t ^ k = t ^ (k - 2 * j) * t ^ j * t ^ j := by
      rw [← za _ _ (by omega) (by omega), ← za _ _ (by omega) (by omega)]; congr 1; ring
    have k1 : t ^ (j - 1) * t = t ^ j := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [r4, r3, r1, r2]
    have hpt := hp (env "a" + env "b" * t ^ j)
    generalize I.sin (env "a" + env "b" * t ^ j) = S at hpt ⊢
    generalize I.cos (env "a" + env "b" * t ^ j) = C at hpt ⊢
    generalize t ^ (k - 2 * j) = P0
    generalize t ^ (j - 1) = N1 at k1 ⊢
    generalize t ^ j = Xn at k1 ⊢
    rw [hW1e, hPve]
    clear_value W2 W1 Pv
    simp only [h_m, h_n, h_p] at hU2 ⊢
    push_cast
    linear_combination (C^2*P0*Rm*Xn^2 + N1*P0*Rm*S^2*Xn*t) * hU2 + (-N1*P0*Rm*W2*Xn*env "b"^2*(j : 𝕜)^2*(q : 𝕜)*t - 2*N1*P0*Rm*W2*Xn*env "b"^2*(j : 𝕜)^2*t + P0*Rm*W2*Xn^2*env "b"^2*(j : 𝕜)^2*(q : 𝕜) + 2*P0*Rm*W2*Xn^2*env "b"^2*(j : 𝕜)^2 + P0*Rm*Xn^2) * hpt + (C*P0*Rm*S*W2*env "b"*(k : 𝕜)*(j : 𝕜)*(q : 𝕜) + 2*C*P0*Rm*S*W2*env "b"*(k : 𝕜)*(j : 𝕜) - C*P0*Rm*S*W2*env "b"*(j : 𝕜)^2*(q : 𝕜) - 2*C*P0*Rm*S*W2*env "b"*(j : 𝕜)^2 + C*P0*Rm*S*W2*env "b"*(j : 𝕜)*(q : 𝕜) + 2*C*P0*Rm*S*W2*env "b"*(j : 𝕜) + P0*Rm*S^2*W2*Xn*env "b"^2*(j : 𝕜)^2*(q : 𝕜) + 2*P0*Rm*S^2*W2*Xn*env "b"^2*(j : 𝕜)^2 + P0*Rm*S^2*Xn - P0*Rm*W2*Xn*env "b"^2*(j : 𝕜)^2*(q : 𝕜) - 2*P0*Rm*W2*Xn*env "b"^2*(j : 𝕜)^2) * k1

theorem rule57_nondegenerate_real : rule57_nondegenerate.Holds .real :=
  rubi4112r53Nondeg_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos Real.sin_sq_add_cos_sq

theorem rule57_nondegenerate_complex : rule57_nondegenerate.Holds .complex :=
  rubi4112r53Nondeg_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin Complex.hasDerivAt_cos Complex.sin_sq_add_cos_sq

theorem rule58_nondegenerate_real : rule58_nondegenerate.Holds .real :=
  rubi4112r54Nondeg_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos Real.sin_sq_add_cos_sq

theorem rule58_nondegenerate_complex : rule58_nondegenerate.Holds .complex :=
  rubi4112r54Nondeg_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin Complex.hasDerivAt_cos Complex.sin_sq_add_cos_sq

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 1, m = 1, n = 1, p = -3 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi4112r51_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule55_counterexample_real : ¬ rule55.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule55.conditions rule55.body rule55.result rule55.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" ∨ s = "n" then 1 else 0) (1 : ℝ) (by simp [rule55, Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_neg_four, Toolkit.intValue_neg_five, Toolkit.intValue_neg_six, Toolkit.intValue_neg_seven, Toolkit.intValue_neg_eight, Toolkit.intValue_neg_nine, Toolkit.intValue_neg_ten, Toolkit.intValue_neg_eleven, Toolkit.intValue_neg_twelve, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | (norm_num [Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_neg_four, Toolkit.intValue_neg_five, Toolkit.intValue_neg_six, Toolkit.intValue_neg_seven, Toolkit.intValue_neg_eight, Toolkit.intValue_neg_nine, Toolkit.intValue_neg_ten, Toolkit.intValue_neg_eleven, Toolkit.intValue_neg_twelve, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat]; done) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 2) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 3) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 1); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 2); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 3); linarith) | (intro h; have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (x := 1); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 3) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.intValue_two, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.intValue_neg_six⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.intValue_two) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.intValue_two) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule55, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_neg_four, Toolkit.intValue_neg_five, Toolkit.intValue_neg_six, Toolkit.intValue_neg_seven, Toolkit.intValue_neg_eight, Toolkit.intValue_neg_nine, Toolkit.intValue_neg_ten, Toolkit.intValue_neg_eleven, Toolkit.intValue_neg_twelve, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | (norm_num [Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_neg_four, Toolkit.intValue_neg_five, Toolkit.intValue_neg_six, Toolkit.intValue_neg_seven, Toolkit.intValue_neg_eight, Toolkit.intValue_neg_nine, Toolkit.intValue_neg_ten, Toolkit.intValue_neg_eleven, Toolkit.intValue_neg_twelve, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat]; done) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 2) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 3) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 1); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 2); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 3); linarith) | (intro h; have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (x := 1); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 3) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.intValue_two, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.intValue_neg_six⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.intValue_two) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.intValue_two) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule55.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" ∨ s = "n" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule55, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule55, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_neg_four, Toolkit.intValue_neg_five, Toolkit.intValue_neg_six, Toolkit.intValue_neg_seven, Toolkit.intValue_neg_eight, Toolkit.intValue_neg_nine, Toolkit.intValue_neg_ten, Toolkit.intValue_neg_eleven, Toolkit.intValue_neg_twelve, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at m = 1, n = 1, p = -3 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi4112r52_counterexample_real and rubi4112r52_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule56_counterexample_real : ¬ rule56.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule56.conditions rule56.body rule56.result rule56.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "m" ∨ s = "n" then 1 else 0) (1 : ℝ) (by simp [rule56, Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | positivity | norm_num [Toolkit.intValue_two, Toolkit.intValue_neg_six, Toolkit.exists_intValue_two_nonneg, Toolkit.exists_intValue_neg_six, Toolkit.exists_intValue_neg_one, Toolkit.exists_intValue_neg_four])
    (Eventually.of_forall fun w => by simp [rule56, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | positivity | norm_num [Toolkit.intValue_two, Toolkit.intValue_neg_six, Toolkit.exists_intValue_two_nonneg, Toolkit.exists_intValue_neg_six, Toolkit.exists_intValue_neg_one, Toolkit.exists_intValue_neg_four])
    (fun h w => w * (((rule56.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "p" then -3 else if s = "m" ∨ s = "n" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule56, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule56, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, Toolkit.intValue_neg_six, recEnv] at h <;> norm_num at h

/-- counterexample: at m = 1, n = 1, p = -3 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi4112r52_counterexample_real and rubi4112r52_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule56_counterexample_complex : ¬ rule56.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule56.conditions rule56.body rule56.result rule56.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "m" ∨ s = "n" then 1 else 0) (1 : ℂ) (by simp [rule56, Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | positivity | norm_num [Toolkit.intValue_two, Toolkit.intValue_neg_six, Toolkit.exists_intValue_two_nonneg, Toolkit.exists_intValue_neg_six, Toolkit.exists_intValue_neg_one, Toolkit.exists_intValue_neg_four])
    (Eventually.of_forall fun w => by simp [rule56, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | positivity | norm_num [Toolkit.intValue_two, Toolkit.intValue_neg_six, Toolkit.exists_intValue_two_nonneg, Toolkit.exists_intValue_neg_six, Toolkit.exists_intValue_neg_one, Toolkit.exists_intValue_neg_four])
    (fun h w => w * (((rule56.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "p" then -3 else if s = "m" ∨ s = "n" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule56, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule56, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, Toolkit.intValue_neg_six, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 1, m = 2, n = 1, p = -3 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi4112r53_counterexample_real and rubi4112r53_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule57_counterexample_real : ¬ rule57.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule57.conditions rule57.body rule57.result rule57.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "a" ∨ s = "n" then 1 else if s = "m" then 2 else 0) (1 : ℝ) (by simp [rule57, Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | exact Toolkit.real_sin_one_ne_zero | exact csin1 | positivity | norm_num [Toolkit.intValue_two, Toolkit.intValue_neg_six, ivex2, ivexm6])
    (Eventually.of_forall fun w => by simp [rule57, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | exact Toolkit.real_sin_one_ne_zero | exact csin1 | positivity | norm_num [Toolkit.intValue_two, Toolkit.intValue_neg_six, ivex2, ivexm6])
    (fun h w => w * (((rule57.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "p" then -3 else if s = "a" ∨ s = "n" then 1 else if s = "m" then 2 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule57, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule57, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, Toolkit.intValue_neg_six, Toolkit.real_sin_one_ne_zero, Toolkit.complex_sin_one_ne_zero, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, m = 2, n = 1, p = -3 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi4112r53_counterexample_real and rubi4112r53_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule57_counterexample_complex : ¬ rule57.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule57.conditions rule57.body rule57.result rule57.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "a" ∨ s = "n" then 1 else if s = "m" then 2 else 0) (1 : ℂ) (by simp [rule57, Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | exact Toolkit.real_sin_one_ne_zero | exact Toolkit.complex_sin_one_ne_zero | positivity | norm_num [Toolkit.intValue_two, Toolkit.intValue_neg_six, ivex2, ivexm6])
    (Eventually.of_forall fun w => by simp [rule57, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | exact Toolkit.real_sin_one_ne_zero | exact Toolkit.complex_sin_one_ne_zero | positivity | norm_num [Toolkit.intValue_two, Toolkit.intValue_neg_six, ivex2, ivexm6])
    (fun h w => w * (((rule57.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "p" then -3 else if s = "a" ∨ s = "n" then 1 else if s = "m" then 2 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule57, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule57, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, Toolkit.intValue_neg_six, Toolkit.real_sin_one_ne_zero, Toolkit.complex_sin_one_ne_zero, recEnv] at h <;> norm_num at h

/-- counterexample: at m = 2, n = 1, p = -3 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi4112r54_counterexample_real and rubi4112r54_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule58_counterexample_real : ¬ rule58.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule58.conditions rule58.body rule58.result rule58.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "n" then 1 else if s = "m" then 2 else 0) (1 : ℝ) (by simp [rule58, Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | exact Toolkit.real_sin_one_ne_zero | exact csin1 | positivity | norm_num [Toolkit.intValue_two, Toolkit.intValue_neg_six, ivex2, ivexm6])
    (Eventually.of_forall fun w => by simp [rule58, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | exact Toolkit.real_sin_one_ne_zero | exact csin1 | positivity | norm_num [Toolkit.intValue_two, Toolkit.intValue_neg_six, ivex2, ivexm6])
    (fun h w => w * (((rule58.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "p" then -3 else if s = "n" then 1 else if s = "m" then 2 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule58, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule58, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, Toolkit.intValue_neg_six, Toolkit.real_sin_one_ne_zero, Toolkit.complex_sin_one_ne_zero, recEnv] at h <;> norm_num at h

/-- counterexample: at m = 2, n = 1, p = -3 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi4112r54_counterexample_real and rubi4112r54_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule58_counterexample_complex : ¬ rule58.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule58.conditions rule58.body rule58.result rule58.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "n" then 1 else if s = "m" then 2 else 0) (1 : ℂ) (by simp [rule58, Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | exact Toolkit.real_sin_one_ne_zero | exact csin1 | positivity | norm_num [Toolkit.intValue_two, Toolkit.intValue_neg_six, ivex2, ivexm6])
    (Eventually.of_forall fun w => by simp [rule58, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | exact Toolkit.real_sin_one_ne_zero | exact csin1 | positivity | norm_num [Toolkit.intValue_two, Toolkit.intValue_neg_six, ivex2, ivexm6])
    (fun h w => w * (((rule58.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "p" then -3 else if s = "n" then 1 else if s = "m" then 2 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule58, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule58, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, Toolkit.intValue_neg_six, Toolkit.real_sin_one_ne_zero, Toolkit.complex_sin_one_ne_zero, recEnv] at h <;> norm_num at h

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.12 #53: splitting into two integrals. -/
theorem rubi4112r53Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule57_nondegenerate.conditions
      rule57_nondegenerate.body rule57_nondegenerate.result
      rule57_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule57_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hl1, hn1, hi1, ho1, hi2, ho2, ⟨⟨hn2, hn3⟩, hn4⟩, ⟨⟨⟨hn5, hn6⟩, hn7⟩, hn8⟩, hn9⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.sin (a + b * P.pow v n))
    hd4.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp' (f := fun v => v)
    hd5.self_of_nhds (hasDerivAt_id' t)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.sin (a + b * P.pow v n)) hd1.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (a + b * P.pow t n)) (p + 1) = P.pow (I.sin (a + b * P.pow t n)) p *
    (I.sin (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.sin (a + b * P.pow t n)) (p + 2) = P.pow (I.sin (a + b * P.pow t n)) p *
    (I.sin (a + b * P.pow t n)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) p = W3 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  have hsc4 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule57_nondegenerate_fractional_real : rule57_nondegenerate.HoldsF .real :=
  rubi4112r53Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule57_nondegenerate_fractional_complex : rule57_nondegenerate.HoldsF .complex :=
  rubi4112r53Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.12 #54: splitting into two integrals. -/
theorem rubi4112r54Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule58_nondegenerate.conditions
      rule58_nondegenerate.body rule58_nondegenerate.result
      rule58_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule58_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hl1, hn1, hi1, ho1, hi2, ho2, ⟨⟨hn2, hn3⟩, hn4⟩, ⟨⟨⟨hn5, hn6⟩, hn7⟩, hn8⟩, hn9⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.cos (a + b * P.pow v n))
    hd4.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg).fun_add ((((K.hasDerivAt_comp' (f := fun v => v)
    hd5.self_of_nhds (hasDerivAt_id' t)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.cos (a + b * P.pow v n)) hd1.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (a + b * P.pow t n)) (p + 1) = P.pow (I.cos (a + b * P.pow t n)) p *
    (I.cos (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.cos (a + b * P.pow t n)) (p + 2) = P.pow (I.cos (a + b * P.pow t n)) p *
    (I.cos (a + b * P.pow t n)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) p = W3 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  have hsc4 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule58_nondegenerate_fractional_real : rule58_nondegenerate.HoldsF .real :=
  rubi4112r54Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule58_nondegenerate_fractional_complex : rule58_nondegenerate.HoldsF .complex :=
  rubi4112r54Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.12 #51: raising `p` by 2. -/
theorem rubi4112r51Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule55_nondegenerate.conditions
      rule55_nondegenerate.body rule55_nondegenerate.result
      rule55_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule55_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬n ^ 2 = 0 := by grind
  have hg3 : ¬p + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.sin (a + b * P.pow v n))
    hd2.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp'
    (f := fun v => I.sin (a + b * P.pow v n)) hd1.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (a + b * P.pow t n)) (p + 1) = P.pow (I.sin (a + b * P.pow t n)) p *
    (I.sin (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.sin (a + b * P.pow t n)) (p + 2) = P.pow (I.sin (a + b * P.pow t n)) p *
    (I.sin (a + b * P.pow t n)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlg.combo K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule55_nondegenerate_fractional_real : rule55_nondegenerate.HoldsF .real :=
  rubi4112r51Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule55_nondegenerate_fractional_complex : rule55_nondegenerate.HoldsF .complex :=
  rubi4112r51Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.12 #52: raising `p` by 2. -/
theorem rubi4112r52Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule56_nondegenerate.conditions
      rule56_nondegenerate.body rule56_nondegenerate.result
      rule56_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule56_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬n ^ 2 = 0 := by grind
  have hg3 : ¬p + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.cos (a + b * P.pow v n))
    hd2.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg).fun_add ((((K.hasDerivAt_comp'
    (f := fun v => I.cos (a + b * P.pow v n)) hd1.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (a + b * P.pow t n)) (p + 1) = P.pow (I.cos (a + b * P.pow t n)) p *
    (I.cos (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.cos (a + b * P.pow t n)) (p + 2) = P.pow (I.cos (a + b * P.pow t n)) p *
    (I.cos (a + b * P.pow t n)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlg.combo K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule56_nondegenerate_fractional_real : rule56_nondegenerate.HoldsF .real :=
  rubi4112r52Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule56_nondegenerate_fractional_complex : rule56_nondegenerate.HoldsF .complex :=
  rubi4112r52Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

end OSR.Rubi.S4_1_12
