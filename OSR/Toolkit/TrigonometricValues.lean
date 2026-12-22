module

public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! Sines and cosines at small literals over ℂ as real values, and signs of values at 1. -/

namespace OSR.Toolkit

section
open OSR Filter Topology
set_option maxErrors 400

theorem real_sin_one_pos : 0 < Real.sin 1 :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

theorem real_cos_one_pos : 0 < Real.cos 1 :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

end

section
open OSR Filter Topology

theorem complexSin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem complexCos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem complexSin_two : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem complexCos_two : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem complexSin_three : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem complexCos_three : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem complexSin_four : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem complexCos_four : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem complexSin_five : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem complexCos_five : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem complexSin_six : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem complexCos_six : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem complexSin_seven : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem complexCos_seven : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem complexSin_eight : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem complexCos_eight : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem complexSin_nine : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem complexCos_nine : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem complexSin_ten : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem complexCos_ten : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem complexSin_eleven : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem complexCos_eleven : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem complexSin_twelve : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem complexCos_twelve : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

theorem complex_one_add_sin_one_ne_zero : (1:ℂ) + Complex.sin 1 ≠ 0 := by
  have pos : 0 < (1:ℝ) + Real.sin 1 := by linarith [real_sin_one_pos]
  have e := Complex.ofReal_sin 1
  norm_num only [Complex.ofReal_one] at e
  rw [← e, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact_mod_cast pos.ne'

theorem complex_one_add_cos_one_ne_zero : (1:ℂ) + Complex.cos 1 ≠ 0 := by
  have pos : 0 < (1:ℝ) + Real.cos 1 := by linarith [real_cos_one_pos]
  have e := Complex.ofReal_cos 1
  norm_num only [Complex.ofReal_one] at e
  rw [← e, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact_mod_cast pos.ne'

theorem complex_one_add_sinh_one_ne_zero : (1:ℂ) + Complex.sinh 1 ≠ 0 := by
  have pos : 0 < (1:ℝ) + Real.sinh 1 := by linarith [Real.sinh_pos_iff.mpr (zero_lt_one : (0:ℝ) < 1)]
  have e := Complex.ofReal_sinh 1
  norm_num only [Complex.ofReal_one] at e
  rw [← e, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact_mod_cast pos.ne'

theorem complex_one_add_cosh_one_ne_zero : (1:ℂ) + Complex.cosh 1 ≠ 0 := by
  have pos : 0 < (1:ℝ) + Real.cosh 1 := by linarith [Real.cosh_pos (1:ℝ)]
  have e := Complex.ofReal_cosh 1
  norm_num only [Complex.ofReal_one] at e
  rw [← e, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact_mod_cast pos.ne'

end

end OSR.Toolkit
