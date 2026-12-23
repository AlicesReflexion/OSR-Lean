module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import OSR.Toolkit.LinearCombination

@[expose] public section

/-!
# Linear combinations of integrals: half of an arctangent

`arctan (v + √(1 + v²)) = π/4 + arctan(v)/2` for every real `v`.  The rules on
`ArcTan[v + s Sqrt[w]]` with `s² = 1` and `w = 1 + v²` need it over `ℝ` only.
-/

namespace OSR.Toolkit

open OSR OSR.FractionalPower

theorem arctan_add_sqrt (v : ℝ) :
    Real.arctan (v + √(v ^ 2 + 1)) = Real.pi / 4 + Real.arctan v / 2 := by
  have h0 : (0 : ℝ) ≤ v ^ 2 + 1 := by positivity
  have h1 := Real.sq_sqrt h0
  have hr := Real.sqrt_nonneg (v ^ 2 + 1)
  have hy : 0 < v + √(v ^ 2 + 1) := by nlinarith [Real.sqrt_nonneg (v ^ 2 + 1)]
  generalize √(v ^ 2 + 1) = r at *
  have e1 : v = ((v + r) ^ 2 - 1) / (2 * (v + r)) := by
    field_simp
    linear_combination -h1
  generalize v + r = y at *
  subst e1
  have hy1 : 0 < y + 1 := by linarith
  have h2 : -1 < (y - 1) / (y + 1) := by rw [lt_div_iff₀ hy1]; linarith
  have h3 : (y - 1) / (y + 1) < 1 := by rw [div_lt_one hy1]; linarith
  have h4 := Real.arctan_add (x := 1) (y := (y - 1) / (y + 1)) (by rwa [one_mul])
  have h5 := Real.two_mul_arctan h2 h3
  have e2 : (1 + (y - 1) / (y + 1)) / (1 - 1 * ((y - 1) / (y + 1))) = y := by
    field_simp
    ring
  have e3 : 2 * ((y - 1) / (y + 1)) / (1 - ((y - 1) / (y + 1)) ^ 2) = (y ^ 2 - 1) / (2 * y) := by
    have h6 : 1 - ((y - 1) / (y + 1)) ^ 2 = 4 * y / (y + 1) ^ 2 := by field_simp; ring
    rw [h6]
    field_simp
    ring
  rw [e2, Real.arctan_one] at h4
  rw [e3] at h5
  rw [← h4, ← h5]
  ring

/-- The laws for a square root under an arctangent. -/
structure ArctanLaws {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (P : PowerExt I) :
    Prop extends Laws I P where
  half : ∀ v s : 𝕜, s ^ 2 = 1 → I.arctanDefined v ∧
    I.arctan (v + s * I.root (v ^ 2 + 1) 2) = I.pi * s * 4⁻¹ + 2⁻¹ * I.arctan v
  half_inv : ∀ v s : 𝕜, s ^ 2 = 1 →
    I.arctan (v + s * I.root (v ^ 2 + 1) 2)⁻¹ = I.pi * s * 4⁻¹ - 2⁻¹ * I.arctan v

private theorem real_half (v s : ℝ) (hs : s ^ 2 = 1) :
    Real.arctan (v + s * √(v ^ 2 + 1)) = Real.pi * s * 4⁻¹ + 2⁻¹ * Real.arctan v := by
  rcases mul_self_eq_one_iff.1 ((sq s).symm.trans hs) with rfl | rfl
  · rw [one_mul, arctan_add_sqrt]; ring
  · have h := arctan_add_sqrt (-v)
    rw [neg_sq, Real.arctan_neg] at h
    rw [show v + -1 * √(v ^ 2 + 1) = -(-v + √(v ^ 2 + 1)) by ring, Real.arctan_neg, h]
    ring

theorem ArctanLaws.real : ArctanLaws Interp.real PowerExt.real where
  toLaws := Laws.real
  half v s hs := ⟨trivial, real_half v s hs⟩
  half_inv v s hs := by
    change Real.arctan (v + s * √(v ^ 2 + 1))⁻¹ = _
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ v ^ 2 + 1 by positivity)
    have h2 := real_half (-v) s hs
    rw [neg_sq, Real.arctan_neg] at h2
    have h3 : (v + s * √(v ^ 2 + 1)) * (-v + s * √(v ^ 2 + 1)) = 1 := by
      linear_combination √(v ^ 2 + 1) ^ 2 * hs + h1
    rw [inv_eq_of_mul_eq_one_right h3, h2]
    change _ = Real.pi * s * 4⁻¹ - 2⁻¹ * Real.arctan v
    ring

end OSR.Toolkit
