module

public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.LinearCombinationFunctions

@[expose] public section

/-! # Sine and cosine as rational functions of one exponential

For `ι² = -1` and an angle `u`, one nonzero `X` (the value of `exp (ι u)`) gives `exp` at every
integer multiple of `ι u`, `cos u`, and `sin u`.  A rule that rewrites a trigonometric integrand with
exponentials is then an identity between rational functions of `X`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- What `X = exp (ι u)` determines. Each clause takes the argument in any form that equals the
stated one. -/
structure ExpForm (I : Interp 𝕜) (ι u X : 𝕜) : Prop where
  ne : X ≠ 0
  exp : ∀ (k : ℤ) (v : 𝕜), v = k * (ι * u) → I.exp v = X ^ k
  cos : ∀ v, v = u → I.cos v = (X + X⁻¹) * 2⁻¹
  sin : ∀ v, v = u → I.sin v = -ι * (X - X⁻¹) * 2⁻¹

theorem ExpForm.exp_mul {ι u X : 𝕜} (h : ExpForm I ι u X) (L : Laws I P) (k : ℤ) (v w : 𝕜)
    (hv : v + w = k * (ι * u)) : I.exp v * I.exp w = X ^ k := by
  rw [← h.exp k _ hv, L.fn.exp_add]

theorem Laws.expForm [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) {ι : 𝕜} (hι : ι ^ 2 = -1)
    (u : 𝕜) : ExpForm I ι u (I.exp (ι * u)) := by
  have h1 := H.exp hι (v := ι * u) (u := u) rfl
  have h2 := H.exp_neg hι (v := -(ι * u)) (u := u) rfl
  have h3 := L.exp_int_mul (-1) (ι * u)
  rw [show ((-1 : ℤ) : 𝕜) * (ι * u) = -(ι * u) by push_cast; ring, zpow_neg_one] at h3
  refine ⟨L.fn.exp_ne _, fun k v hv => hv ▸ L.exp_int_mul k _, ?_, ?_⟩
  · rintro v rfl
    rw [← h3, h1, h2]
    field_simp
    ring
  · rintro v rfl
    rw [← h3, h1, h2]
    field_simp
    linear_combination (2 * I.sin v) * hι

end OSR.Toolkit
