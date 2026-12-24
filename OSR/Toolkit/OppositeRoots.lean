module

public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.OppositeArguments

@[expose] public section

/-!
# `√u √v = √(u v)` for `u = r + g x` and `v = s - (s g/r) x` with `r, s > 0`

Then `u/r + v/s = 2`, so over ℂ the imaginary parts of `u` and `v` have opposite signs, and `u v` is off the cut.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

theorem opposite_sqrt_mul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {u v : ℂ} (h : s * u + r * v = 2 * (r * s))
    (hu : u ∈ Complex.slitPlane) (hv : v ∈ Complex.slitPlane) :
    u * v ∈ Complex.slitPlane ∧ FnC.sqrt (u * v) = FnC.sqrt u * FnC.sqrt v := by
  have h1 : s * u.im + r * v.im = 0 := by simpa using congrArg Complex.im h
  have h2 : s * u.re + r * v.re = 2 * (r * s) := by simpa using congrArg Complex.re h
  have h3 : v.im = -(s / r * u.im) := by field_simp; linear_combination h1
  have hq : 0 < s / r := div_pos hs hr
  refine ⟨?_, cpow_mul_of_im _ hu hv ?_⟩
  · by_cases hb : u.im = 0
    · have hb' : v.im = 0 := by rw [h3, hb]; ring
      refine .inl ?_
      rw [Complex.mul_re, hb, zero_mul, sub_zero]
      exact mul_pos (hu.resolve_right fun h => h hb) (hv.resolve_right fun h => h hb')
    · by_cases hi : (u * v).im = 0
      · refine .inl ?_
        have h4 : r * v.re = s * u.re := by
          have h5 : u.im * (r * v.re - s * u.re) = 0 := by
            rw [Complex.mul_im] at hi
            linear_combination r * hi - u.re * h1
          linear_combination (mul_eq_zero.1 h5).resolve_left hb
        have h6 : u.re = r := by
          have : s * u.re = s * r := by linear_combination 2⁻¹ * h2 - 2⁻¹ * h4
          exact mul_left_cancel₀ hs.ne' this
        have h7 : v.re = s := by
          rw [h6] at h4
          exact mul_left_cancel₀ hr.ne' (h4.trans (mul_comm _ _))
        rw [Complex.mul_re, h6, h7, h3]
        have h8 := mul_pos hq (sq_pos_of_ne_zero hb)
        nlinarith [mul_pos hr hs]
      · exact .inr hi
  · rw [h3]
    rcases le_total 0 u.im with h | h
    · exact .inl ⟨h, neg_nonpos.2 (mul_nonneg hq.le h)⟩
    · exact .inr ⟨h, neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hq.le h)⟩

/-- `√(f₁ f₂ + g₁ g₂ x²) = √(f₁ + g₁ x) √(f₂ + g₂ x)` for `f₂ g₁ + f₁ g₂ = 0` and `f₁, f₂ > 0`. -/
structure OppositeRoots {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) : Prop where
  mul : ∀ f₁ g₁ f₂ g₂ x : 𝕜, f₂ * g₁ + f₁ * g₂ = 0 → I.lt 0 f₁ → I.lt 0 f₂ → I.rootDefined (f₁ + g₁ * x) 2 →
    I.rootDefined (f₂ + g₂ * x) 2 → f₁ + g₁ * x ≠ 0 → f₂ + g₂ * x ≠ 0 →
      I.rootDefined (f₁ * f₂ + g₁ * g₂ * x ^ 2) 2 ∧
        I.root (f₁ * f₂ + g₁ * g₂ * x ^ 2) 2 = I.root (f₁ + g₁ * x) 2 * I.root (f₂ + g₂ * x) 2

theorem opposite_product {K : Type} [CommRing K] {f₁ g₁ f₂ g₂ : K} (x : K) (h : f₂ * g₁ + f₁ * g₂ = 0) :
    f₁ * f₂ + g₁ * g₂ * x ^ 2 = (f₁ + g₁ * x) * (f₂ + g₂ * x) := by
  linear_combination -x * h

theorem OppositeRoots.realWith (E : Ext ℝ) : OppositeRoots (Interp.real.withExt E) where
  mul f₁ g₁ f₂ g₂ x h _ _ hu hv _ _ := by
    rw [opposite_product x h]
    exact ⟨⟨hu.1, mul_nonneg hu.2 hv.2⟩, Real.sqrt_mul hu.2 _⟩

theorem OppositeRoots.complexWith (E : Ext ℂ) : OppositeRoots (Interp.complex.withExt E) where
  mul f₁ g₁ f₂ g₂ x h h1 h2 hu hv hu0 hv0 := by
    obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ f₁ = r :=
      ⟨f₁.re, by simpa using h1.2.2, Complex.ext rfl (by simpa using h1.2.1)⟩
    obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ f₂ = s :=
      ⟨f₂.re, by simpa using h2.2.2, Complex.ext rfl (by simpa using h2.2.1)⟩
    rw [opposite_product x h]
    obtain ⟨h3, h4⟩ := opposite_sqrt_mul hr hs (u := r + g₁ * x) (v := s + g₂ * x) (by linear_combination x * h)
      (hu.2.resolve_right hu0) (hv.2.resolve_right hv0)
    exact ⟨⟨hu.1, .inl h3⟩, h4⟩

theorem OppositeRoots.offLog (E : Ext ℂ) : OppositeRoots (offLog E) := ⟨(OppositeRoots.complexWith E).mul⟩

end OSR.Toolkit
