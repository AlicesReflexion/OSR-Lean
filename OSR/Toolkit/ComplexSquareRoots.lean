module

public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! The complex square root at nonnegative real numbers and at small literals. -/

namespace OSR.Toolkit

section
open OSR Filter Topology

theorem complexSqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem complexSqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem complexSqrt_ofReal {r : ℝ} (h : 0 ≤ r) : FnC.sqrt (r : ℂ) = ((Real.sqrt r : ℝ) : ℂ) := by
  rw [FnC.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow h]
  norm_num

theorem complexSqrt_two : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := 2) (by norm_num)

theorem complexSqrt_inv_two : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem complexSqrt_three : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := 3) (by norm_num)

theorem complexSqrt_inv_three : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem complexSqrt_four : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := 4) (by norm_num)

theorem complexSqrt_inv_four : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem complexSqrt_five : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := 5) (by norm_num)

theorem complexSqrt_inv_five : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem complexSqrt_six : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := 6) (by norm_num)

theorem complexSqrt_inv_six : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem complexSqrt_seven : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := 7) (by norm_num)

theorem complexSqrt_inv_seven : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem complexSqrt_eight : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := 8) (by norm_num)

theorem complexSqrt_inv_eight : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem complexSqrt_nine : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := 9) (by norm_num)

theorem complexSqrt_inv_nine : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem complexSqrt_ten : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := 10) (by norm_num)

theorem complexSqrt_inv_ten : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem complexSqrt_eleven : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := 11) (by norm_num)

theorem complexSqrt_inv_eleven : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem complexSqrt_twelve : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := 12) (by norm_num)

theorem complexSqrt_inv_twelve : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complexSqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

end

end OSR.Toolkit
