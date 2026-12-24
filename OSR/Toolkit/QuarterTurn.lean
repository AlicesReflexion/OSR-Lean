module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # `a + b sin r` as a square of a sine, for `a ^ 2 = b ^ 2` -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- `a + b sin(2 t) = 2 a sin(t + a π/(4 b)) ^ 2` for `a ^ 2 = b ^ 2`, and its derivative. -/
def QuarterTurn {𝕜 : Type} [RCLike 𝕜] (I : Interp 𝕜) : Prop :=
  ∀ a b r t : 𝕜, b ≠ 0 → a ^ 2 = b ^ 2 → 2 * t = r + a * I.pi * (2 * b)⁻¹ →
    a + b * I.sin r = 2 * a * I.sin t ^ 2 ∧ b * I.cos r = 2 * a * I.sin t * I.cos t

theorem QuarterTurn.realWith (E : Ext ℝ) : QuarterTurn (Interp.real.withExt E) := by
  intro a b r t hb h ht
  change 2 * t = r + a * Real.pi * (2 * b)⁻¹ at ht
  change a + b * Real.sin r = 2 * a * Real.sin t ^ 2 ∧
    b * Real.cos r = 2 * a * Real.sin t * Real.cos t
  have h1 := Real.cos_two_mul t
  have h2 := Real.sin_two_mul t
  have h3 := Real.sin_sq_add_cos_sq t
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with rfl | rfl
  · rw [ht, show r + a * Real.pi * (2 * a)⁻¹ = r + Real.pi / 2 by field_simp] at h1 h2
    rw [Real.cos_add_pi_div_two] at h1
    rw [Real.sin_add_pi_div_two] at h2
    exact ⟨by linear_combination -a * h1 - 2 * a * h3, by linear_combination a * h2⟩
  · rw [ht, show r + -b * Real.pi * (2 * b)⁻¹ = r - Real.pi / 2 by field_simp; ring] at h1 h2
    rw [Real.cos_sub_pi_div_two] at h1
    rw [Real.sin_sub_pi_div_two] at h2
    exact ⟨by linear_combination b * h1 + 2 * b * h3, by linear_combination -b * h2⟩

theorem QuarterTurn.complexWith (E : Ext ℂ) : QuarterTurn (Interp.complex.withExt E) := by
  intro a b r t hb h ht
  change 2 * t = r + a * (Real.pi : ℂ) * (2 * b)⁻¹ at ht
  change a + b * Complex.sin r = 2 * a * Complex.sin t ^ 2 ∧
    b * Complex.cos r = 2 * a * Complex.sin t * Complex.cos t
  have h1 := Complex.cos_two_mul t
  have h2 := Complex.sin_two_mul t
  have h3 := Complex.sin_sq_add_cos_sq t
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with rfl | rfl
  · rw [ht, show r + a * (Real.pi : ℂ) * (2 * a)⁻¹ = r + (Real.pi : ℂ) / 2 by field_simp] at h1 h2
    rw [Complex.cos_add_pi_div_two] at h1
    rw [Complex.sin_add_pi_div_two] at h2
    exact ⟨by linear_combination -a * h1 - 2 * a * h3, by linear_combination a * h2⟩
  · rw [ht, show r + -b * (Real.pi : ℂ) * (2 * b)⁻¹ = r - (Real.pi : ℂ) / 2 by
      field_simp; ring] at h1 h2
    rw [Complex.cos_sub_pi_div_two] at h1
    rw [Complex.sin_sub_pi_div_two] at h2
    exact ⟨by linear_combination b * h1 + 2 * b * h3, by linear_combination -b * h2⟩

end OSR.Toolkit
