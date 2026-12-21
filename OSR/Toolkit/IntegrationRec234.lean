module

public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec234_exp_two_lin (a b t : ℝ) :
    Real.exp (2 * a + 2 * b * t) = (Real.cosh (a + b * t) + Real.sinh (a + b * t)) ^ 2 := by
  rw [Real.cosh_add_sinh, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `1 - (c + d tanh u)^2 = -d (c - d + c exp(2 u)) / cosh^2 u` when `(c - d)^2 = 1`. -/
theorem one_sub_sq_tanh {c d : ℝ} (hcd : (c - d) ^ 2 = 1) (u : ℝ) :
    1 - (c + d * Real.tanh u) ^ 2 =
      -d * (c - d + c * (Real.cosh u + Real.sinh u) ^ 2) / Real.cosh u ^ 2 := by
  have hC : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hcs := Real.cosh_sq_sub_sinh_sq u
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination (-Real.cosh u ^ 2) * hcd + (d ^ 2 - c * d) * hcs

theorem den_facts {c d : ℝ} (hcd : (c - d) ^ 2 = 1) {u : ℝ}
    (h : 1 - (c + d * Real.tanh u) ^ 2 ≠ 0) :
    d ≠ 0 ∧ c - d + c * (Real.cosh u + Real.sinh u) ^ 2 ≠ 0 := by
  rw [one_sub_sq_tanh hcd] at h
  have h' := div_ne_zero_iff.mp h
  have h'' := mul_ne_zero_iff.mp h'.1
  exact ⟨neg_ne_zero.mp h''.1, h''.2⟩

theorem deriv_eq {b c d : ℝ} (hcd : (c - d) ^ 2 = 1) {u : ℝ}
    (h : 1 - (c + d * Real.tanh u) ^ 2 ≠ 0) :
    (1 - (c + d * Real.tanh u) ^ 2)⁻¹ * (d * (b / Real.cosh u ^ 2)) =
      -b * (c - d + c * (Real.cosh u + Real.sinh u) ^ 2)⁻¹ := by
  obtain ⟨hd, hD⟩ := den_facts hcd h
  have hC : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  rw [one_sub_sq_tanh hcd]
  field_simp

end

end OSR.Toolkit
