module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Where `x^n` is defined, `x^(-n) = (x^n)⁻¹` and `x^n ≠ 0`. -/
theorem npow_inv {x n : ℝ} (h : 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, n = k) :
    x ^ (-n) = (x ^ n)⁻¹ ∧ x ^ n ≠ 0 := by
  rcases h with h | ⟨h, k, rfl⟩
  · exact ⟨Real.rpow_neg h.le _, (Real.rpow_pos_of_pos h _).ne'⟩
  · rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, zpow_neg]
    exact ⟨rfl, zpow_ne_zero _ h⟩

/-- Where `x^n` is defined, `x^(n k) = (x^n)^k` for an integer `k`. -/
theorem section1StatedRewrites_pow_mul_int {x n : ℝ} (k : ℤ) (h : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j) :
    x ^ (n * k) = (x ^ n) ^ k := by
  rcases h with h | ⟨h, j, rfl⟩
  · rw [Real.rpow_mul h.le, Real.rpow_intCast]
  · rw [← Int.cast_mul, Real.rpow_intCast, Real.rpow_intCast, zpow_mul]

/-- `b + a x^(-n) = (x^n)⁻¹ (a + b x^n)` where `x^n` is defined. -/
theorem flip_eq {x n : ℝ} (a b : ℝ) (h : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j) :
    b + a * x ^ (-n) = (x ^ n)⁻¹ * (a + b * x ^ n) := by
  obtain ⟨e, hne⟩ := npow_inv h
  rw [e]
  field_simp
  ring

end

end OSR.Toolkit
