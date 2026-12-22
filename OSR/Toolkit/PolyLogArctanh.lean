module

public import OSR.Toolkit.PolyLogArcs

/-! # Powers of `a + b arctanh (c x)` over `d + e x`

With `A' = b q` and `v' = -2 q v`, `-A² ln (1 - v) + b A Li₂ v + b² Li₃ v / 2` has the derivative
`-A² (ln (1 - v))'`, and the same holds for `A³`. The rules take the difference of this for
`1 - v = 2 / (1 + c x)` and for `1 - v = 2 c (d + e x) / ((c d + e) (1 + c x))`. -/

@[expose] public section

noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
  {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜} {A v l : 𝕜 → 𝕜} {b c d e l' q t : 𝕜}

omit [CharZero 𝕜] in
/-- The derivatives of `Li₂ v`, `Li₃ v`, and `Li₄ v`, for `v' = -2 q v`. -/
theorem PolyLogCalc.descent (pl : PolyLogCalc I L D) (hD : v t ∈ D) (h0 : v t ≠ 0)
    (hv : HasDerivAt v (v t * (-(2 * q))) t) (e1 : I.ln (1 - v t) = l t) :
    HasDerivAt (fun x => L 2 (v x)) (2 * q * l t) t ∧
      HasDerivAt (fun x => L 3 (v x)) (-(2 * q * L 2 (v t))) t ∧
      HasDerivAt (fun x => L 4 (v x)) (-(2 * q * L 3 (v t))) t := by
  have h1 := pl.comp (s := 1) hD h0 hv
  have h2 := pl.comp (s := 2) hD h0 hv
  have h3 := pl.comp (s := 3) hD h0 hv
  rw [one_add_one_eq_two, pl.one _ hD, e1] at h1
  rw [two_add_one_eq_three] at h2
  rw [three_add_one_eq_four] at h3
  exact ⟨h1.congr_deriv (by ring), h2.congr_deriv (by ring), h3.congr_deriv (by ring)⟩

theorem PolyLogCalc.arctanh_sq (pl : PolyLogCalc I L D) (hA : HasDerivAt A (b * q) t)
    (hD : v t ∈ D) (h0 : v t ≠ 0) (hv : HasDerivAt v (v t * (-(2 * q))) t)
    (e1 : I.ln (1 - v t) = l t) (hl : HasDerivAt l l' t) :
    HasDerivAt (fun x => -(A x ^ 2 * l x) + b * A x * L 2 (v x) + b ^ 2 * 2⁻¹ * L 3 (v x))
      (-(A t ^ 2 * l')) t := by
  obtain ⟨h1, h2, -⟩ := pl.descent hD h0 hv e1
  refine ((((hA.fun_pow 2).fun_mul hl).fun_neg.fun_add ((hA.const_mul b).fun_mul h1)).fun_add
    (h2.const_mul (b ^ 2 * 2⁻¹))).congr_deriv ?_
  push_cast
  ring

theorem PolyLogCalc.arctanh_cube (pl : PolyLogCalc I L D) (hA : HasDerivAt A (b * q) t)
    (hD : v t ∈ D) (h0 : v t ≠ 0) (hv : HasDerivAt v (v t * (-(2 * q))) t)
    (e1 : I.ln (1 - v t) = l t) (hl : HasDerivAt l l' t) :
    HasDerivAt (fun x => -(A x ^ 3 * l x) + 3 * b * 2⁻¹ * A x ^ 2 * L 2 (v x) +
      3 * b ^ 2 * 2⁻¹ * A x * L 3 (v x) + 3 * b ^ 3 * 4⁻¹ * L 4 (v x)) (-(A t ^ 3 * l')) t := by
  obtain ⟨h1, h2, h3⟩ := pl.descent hD h0 hv e1
  refine (((((hA.fun_pow 3).fun_mul hl).fun_neg.fun_add
    (((hA.fun_pow 2).const_mul (3 * b * 2⁻¹)).fun_mul h1)).fun_add
      ((hA.const_mul (3 * b ^ 2 * 2⁻¹)).fun_mul h2)).fun_add
        (h3.const_mul (3 * b ^ 3 * 4⁻¹))).congr_deriv ?_
  push_cast
  ring

/-- The logarithm of `u = 2 c (d + e x) / ((c d + e) (1 + c x))`, and `v = 1 - u`. -/
theorem shifted_arg (hln : ∀ z, I.lnDefined z → z ≠ 0 ∧ HasDerivAt I.ln z⁻¹ z)
    (h1 : 1 + c * t ≠ 0) (h2 : 1 - c * t ≠ 0) (h3 : c * d + e ≠ 0) (h4 : c * d - e ≠ 0)
    (hu : I.lnDefined (2 * c * (d + e * t) * ((1 + c * t)⁻¹ * (c * d + e)⁻¹))) :
    1 + -(2 * c * (d + e * t) * ((1 + c * t)⁻¹ * (c * d + e)⁻¹)) ≠ 0 ∧
      HasDerivAt (fun x => 1 + -(2 * c * (d + e * x) * ((1 + c * x)⁻¹ * (c * d + e)⁻¹)))
        ((1 + -(2 * c * (d + e * t) * ((1 + c * t)⁻¹ * (c * d + e)⁻¹))) *
          -(2 * (c * (1 - (c * t) ^ 2)⁻¹))) t ∧
      HasDerivAt (fun x => I.ln (2 * c * (d + e * x) * ((1 + c * x)⁻¹ * (c * d + e)⁻¹)))
        (e * (d + e * t)⁻¹ - c * (1 + c * t)⁻¹) t := by
  have hd := ((hasDerivAt_add_mul d e t).const_mul (2 * c)).fun_mul
    (((hasDerivAt_add_mul 1 c t).fun_inv h1).mul_const (c * d + e)⁻¹)
  obtain ⟨n0, hl⟩ := hln _ hu
  have h5 : d + e * t ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul n0)
  have h6 : c ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul n0))
  have e1 : 1 + -(2 * c * (d + e * t) * ((1 + c * t)⁻¹ * (c * d + e)⁻¹)) =
      -((c * d - e) * (1 - c * t) * ((1 + c * t)⁻¹ * (c * d + e)⁻¹)) := by
    field_simp
    ring
  refine ⟨?_, (hd.fun_neg.const_add 1).congr_deriv ?_, (hl.comp t hd).congr_deriv ?_⟩
  · rw [e1]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero h4 h2)
      (mul_ne_zero (inv_ne_zero h1) (inv_ne_zero h3)))
  · rw [e1, show 1 - (c * t) ^ 2 = (1 + c * t) * (1 - c * t) by ring]
    field_simp
    ring
  · field_simp
    ring

/-- The two logarithms and polylogarithms are defined over ℝ for `c² d² > e²`. -/
theorem real_shifted_arg {c d e x : ℝ} (h : e ^ 2 < c ^ 2 * d ^ 2) (h1 : -1 < c * x)
    (h2 : c * x < 1) : c * d + e ≠ 0 ∧ c * d - e ≠ 0 ∧ 0 < 2 * (1 + c * x)⁻¹ ∧
      0 < 2 * c * (d + e * x) * ((1 + c * x)⁻¹ * (c * d + e)⁻¹) := by
  have h3 : 0 < (c * d + e) * (c * d - e) := by nlinarith
  have h4 := left_ne_zero_of_mul h3.ne'
  have h5 : 0 < (1 + c * x)⁻¹ := inv_pos.2 (by linarith)
  refine ⟨h4, right_ne_zero_of_mul h3.ne', by positivity, ?_⟩
  have h6 : 0 < (c * d + e) * (c * d + e * (c * x)) := by
    have : 0 < (c * d + e) ^ 2 := by positivity
    nlinarith [mul_pos h3 (show 0 < 1 - c * x by linarith),
      mul_pos this (show 0 < 1 + c * x by linarith)]
  rw [show 2 * c * (d + e * x) * ((1 + c * x)⁻¹ * (c * d + e)⁻¹) =
    2 * (1 + c * x)⁻¹ * ((c * d + e) * (c * d + e * (c * x))) * ((c * d + e)⁻¹) ^ 2 by
      field_simp]
  positivity

end OSR.Toolkit
