module

public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec237_exp_two_lin (a b t : ℝ) :
    Real.exp (2 * a + 2 * b * t) = Real.exp (a + b * t) ^ 2 := by
  rw [show 2 * a + 2 * b * t = ((2 : ℕ) : ℝ) * (a + b * t) by push_cast; ring, Real.exp_nat_mul]

theorem tanh_exp (u : ℝ) :
    Real.tanh u = (Real.exp u ^ 2 - 1) / (Real.exp u ^ 2 + 1) := by
  have hy := (Real.exp_pos u).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  field_simp

theorem cosh_exp (u : ℝ) : Real.cosh u = (Real.exp u ^ 2 + 1) / (2 * Real.exp u) := by
  have hy := (Real.exp_pos u).ne'
  rw [Real.cosh_eq, Real.exp_neg]
  field_simp

theorem sinh_exp (u : ℝ) : Real.sinh u = (Real.exp u ^ 2 - 1) / (2 * Real.exp u) := by
  have hy := (Real.exp_pos u).ne'
  rw [Real.sinh_eq, Real.exp_neg]
  field_simp

theorem one_sub_sq_tanh_factor (c d y : ℝ) (hy : y ≠ 0) :
    1 - (c + d * ((y ^ 2 - 1) / (y ^ 2 + 1))) ^ 2 =
      (1 - c + d + (1 - c - d) * y ^ 2) * (1 + c - d + (1 + c + d) * y ^ 2) /
        (y ^ 2 + 1) ^ 2 := by
  have h1 : y ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem dens_tanh {a b c d w : ℝ}
    (h : 1 - (c + d * Real.tanh (a + b * w)) ^ 2 ≠ 0) :
    1 - c + d + (1 - c - d) * Real.exp (2 * a + 2 * b * w) ≠ 0 ∧
      1 + c - d + (1 + c + d) * Real.exp (2 * a + 2 * b * w) ≠ 0 := by
  rw [tanh_exp, one_sub_sq_tanh_factor c d _ (Real.exp_pos _).ne'] at h
  rw [integrationRec237_exp_two_lin]
  have h' := div_ne_zero_iff.mp h
  exact mul_ne_zero_iff.mp h'.1

theorem deriv_val_tanh {a b c d t : ℝ}
    (hY : 1 - (c + d * Real.tanh (a + b * t)) ^ 2 ≠ 0) :
    (1 - (c + d * Real.tanh (a + b * t)) ^ 2)⁻¹ * (d * (b / Real.cosh (a + b * t) ^ 2)) =
      b * (-(1 - c - d) * Real.exp (2 * a + 2 * b * t) *
          (1 - c + d + (1 - c - d) * Real.exp (2 * a + 2 * b * t))⁻¹ +
        (1 + c + d) * Real.exp (2 * a + 2 * b * t) *
          (1 + c - d + (1 + c + d) * Real.exp (2 * a + 2 * b * t))⁻¹) := by
  obtain ⟨hD1, hD2⟩ := dens_tanh hY
  rw [integrationRec237_exp_two_lin] at hD1 hD2 ⊢
  rw [tanh_exp, one_sub_sq_tanh_factor c d _ (Real.exp_pos _).ne', cosh_exp]
  have hy := (Real.exp_pos (a + b * t)).ne'
  generalize Real.exp (a + b * t) = y at hy hD1 hD2 ⊢
  have h1 : y ^ 2 + 1 ≠ 0 := by positivity
  generalize hE1 : 1 - c + d + (1 - c - d) * y ^ 2 = D1 at hD1 ⊢
  generalize hE2 : 1 + c - d + (1 + c + d) * y ^ 2 = D2 at hD2 ⊢
  field_simp
  rw [← hE1, ← hE2]
  ring

/-- `(1 - (1/z)^2)⁻¹ (-z' / z^2) = (1 - z^2)⁻¹ z'`. -/
theorem inv_deriv_val {z z' : ℝ} (h0 : z ≠ 0) (hY : 1 - z ^ 2 ≠ 0) :
    (1 - (z⁻¹) ^ 2)⁻¹ * (-z' / z ^ 2) = (1 - z ^ 2)⁻¹ * z' := by
  have hY3 : z ^ 2 - 1 ≠ 0 := by intro h; apply hY; linarith
  rw [inv_pow, show (1 - (z ^ 2)⁻¹) = (z ^ 2 - 1) / z ^ 2 by field_simp]
  rw [show (1 - z ^ 2) = -(z ^ 2 - 1) by ring]
  field_simp

theorem one_sub_sq_ne_of_inv {z : ℝ} (h1 : -1 < z⁻¹) (h2 : z⁻¹ < 1) :
    1 - z ^ 2 ≠ 0 := by
  by_cases h0 : z = 0
  · rw [h0]; norm_num
  have hlt : (z⁻¹) ^ 2 < 1 := by rw [sq_lt_one_iff_abs_lt_one, abs_lt]; exact ⟨h1, h2⟩
  have hp : 0 < z ^ 2 := by positivity
  rw [inv_pow, inv_lt_one₀ hp] at hlt
  linarith

theorem one_sub_sq_coth_factor (c d y : ℝ) (hy : y ^ 2 - 1 ≠ 0) :
    1 - (c + d * ((y ^ 2 + 1) / (y ^ 2 - 1))) ^ 2 =
      (1 + c - d - (1 + c + d) * y ^ 2) * (1 - c + d - (1 - c - d) * y ^ 2) /
        (y ^ 2 - 1) ^ 2 := by
  field_simp
  ring

theorem coth_exp {u : ℝ} (hs : Real.sinh u ≠ 0) :
    Fn.coth u = (Real.exp u ^ 2 + 1) / (Real.exp u ^ 2 - 1) := by
  have hy := (Real.exp_pos u).ne'
  have hs' : Real.exp u ^ 2 - 1 ≠ 0 := by
    intro h; apply hs; rw [sinh_exp, h, zero_div]
  rw [Fn.coth, tanh_exp]
  field_simp

theorem dens_coth {a b c d w : ℝ} (hs : Real.sinh (a + b * w) ≠ 0)
    (h : 1 - (c + d * Fn.coth (a + b * w)) ^ 2 ≠ 0) :
    1 + c - d - (1 + c + d) * Real.exp (2 * a + 2 * b * w) ≠ 0 ∧
      1 - c + d - (1 - c - d) * Real.exp (2 * a + 2 * b * w) ≠ 0 := by
  have hs' : Real.exp (a + b * w) ^ 2 - 1 ≠ 0 := by
    intro h; apply hs; rw [sinh_exp, h, zero_div]
  rw [coth_exp hs, one_sub_sq_coth_factor c d _ hs'] at h
  rw [integrationRec237_exp_two_lin]
  have h' := div_ne_zero_iff.mp h
  exact mul_ne_zero_iff.mp h'.1

theorem deriv_val_coth {a b c d t : ℝ} (hs : Real.sinh (a + b * t) ≠ 0)
    (hY : 1 - (c + d * Fn.coth (a + b * t)) ^ 2 ≠ 0) :
    (1 - (c + d * Fn.coth (a + b * t)) ^ 2)⁻¹ * (d * (-b / Real.sinh (a + b * t) ^ 2)) =
      b * (-(1 + c + d) * Real.exp (2 * a + 2 * b * t) *
          (1 + c - d - (1 + c + d) * Real.exp (2 * a + 2 * b * t))⁻¹ +
        (1 - c - d) * Real.exp (2 * a + 2 * b * t) *
          (1 - c + d - (1 - c - d) * Real.exp (2 * a + 2 * b * t))⁻¹) := by
  obtain ⟨hD1, hD2⟩ := dens_coth hs hY
  have hs' : Real.exp (a + b * t) ^ 2 - 1 ≠ 0 := by
    intro h; apply hs; rw [sinh_exp, h, zero_div]
  rw [integrationRec237_exp_two_lin] at hD1 hD2 ⊢
  rw [coth_exp hs, one_sub_sq_coth_factor c d _ hs', sinh_exp]
  have hy := (Real.exp_pos (a + b * t)).ne'
  generalize Real.exp (a + b * t) = y at hy hs' hD1 hD2 ⊢
  generalize hE1 : 1 + c - d - (1 + c + d) * y ^ 2 = D1 at hD1 ⊢
  generalize hE2 : 1 - c + d - (1 - c - d) * y ^ 2 = D2 at hD2 ⊢
  field_simp
  rw [← hE1, ← hE2]
  ring

end

end OSR.Toolkit
