module

public import OSR.Toolkit.InverseSine
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! Derivatives of `(d + e x²) ^ p (a + b arcsin (c x)) ^ n` and its relatives. -/

namespace OSR.Toolkit
open Filter Topology

/-- A power of a product splits for a positive factor or an integer exponent. -/
theorem mul_rpow_of {d u p : ℝ} (hp : 0 < d ∨ ∃ k : ℤ, p = k) (hu : 0 < u) :
    (d * u) ^ p = d ^ p * u ^ p := by
  rcases hp with h | ⟨k, rfl⟩
  · exact Real.mul_rpow h.le hu.le
  · simp only [Real.rpow_intCast, mul_zpow]

/-- Integration by parts for `(d + σ c² d x²)^p U^n`, where `U' = s b c / √(1 + σ c² x²)`. -/
theorem hasDerivAt_weighted_power {b c d n p s σ t : ℝ} {U Φ₁ Φ₂ : ℝ → ℝ}
    (hr : 0 < 1 + σ * c ^ 2 * t ^ 2) (hd : d ≠ 0) (hp : 0 < d ∨ ∃ k : ℤ, p = k)
    (hU : HasDerivAt U (s * b * c * (√(1 + σ * c ^ 2 * t ^ 2))⁻¹) t) (hU0 : U t ≠ 0)
    (h₁ : HasDerivAt Φ₁ ((d * (1 + σ * c ^ 2 * t ^ 2)) ^ (p - 1) * U t ^ n) t)
    (h₂ : HasDerivAt Φ₂ (t * (1 + σ * c ^ 2 * t ^ 2) ^ (p - 1 / 2) * U t ^ (n - 1)) t) :
    HasDerivAt (fun x => x * (d * (1 + σ * c ^ 2 * x ^ 2)) ^ p * U x ^ n + 2 * d * p * Φ₁ x -
      s * b * c * n * d ^ p * Φ₂ x)
      ((2 * p + 1) * ((d * (1 + σ * c ^ 2 * t ^ 2)) ^ p * U t ^ n)) t := by
  have hr0 := hr.ne'
  have hW0 : d * (1 + σ * c ^ 2 * t ^ 2) ≠ 0 := mul_ne_zero hd hr0
  have dW : HasDerivAt (fun x => d * (1 + σ * c ^ 2 * x ^ 2)) (d * (σ * c ^ 2 * (2 * t))) t := by
    refine ((((hasDerivAt_pow 2 t).const_mul (σ * c ^ 2)).const_add 1).const_mul d).congr_deriv ?_
    push_cast
    ring
  have main := ((((hasDerivAt_id' t).mul (dW.rpow_const (p := p) (Or.inl hW0))).mul
    (hU.rpow_const (p := n) (Or.inl hU0))).add (h₁.const_mul (2 * d * p))).sub
      (h₂.const_mul (s * b * c * n * d ^ p))
  refine (main.congr_of_eventuallyEq (.of_forall fun x => rfl)).congr_deriv ?_
  have eh : (1 + σ * c ^ 2 * t ^ 2) ^ (p - 1 / 2) =
      (1 + σ * c ^ 2 * t ^ 2) ^ p * (√(1 + σ * c ^ 2 * t ^ 2))⁻¹ := by
    rw [Real.rpow_sub hr, Real.sqrt_eq_rpow, div_eq_mul_inv]
  simp only [Pi.mul_apply]
  rw [eh, Real.rpow_sub_one hW0, mul_rpow_of hp hr, div_eq_mul_inv, mul_inv]
  have k1 := mul_inv_cancel₀ hr0
  have k2 := mul_inv_cancel₀ hd
  generalize (1 + σ * c ^ 2 * t ^ 2) ^ p = Q at *
  generalize (√(1 + σ * c ^ 2 * t ^ 2))⁻¹ = q at *
  generalize (1 + σ * c ^ 2 * t ^ 2)⁻¹ = w at *
  generalize d ^ p = D
  generalize U t ^ n = B
  generalize U t ^ (n - 1) = V
  linear_combination 2 * p * D * Q * B * (d * d⁻¹ * k1 + k2)

/-- The rule that lowers `p`. -/
theorem weighted_power_down {b c d e n p s σ t : ℝ} {U Φ₁ Φ₂ : ℝ → ℝ}
    (he : e = σ * c ^ 2 * d) (hr : ∀ᶠ x in 𝓝 t, 0 < 1 + σ * c ^ 2 * x ^ 2) (hd : d ≠ 0)
    (hp : 0 < d ∨ ∃ k : ℤ, p = k) (h0 : 2 * p + 1 ≠ 0)
    (hU : HasDerivAt U (s * b * c * (√(1 + σ * c ^ 2 * t ^ 2))⁻¹) t) (hU0 : U t ≠ 0)
    (h₁ : HasDerivAt Φ₁ ((d + e * t ^ 2) ^ (p - 1) * U t ^ n) t)
    (h₂ : HasDerivAt Φ₂ (t * (1 + σ * c ^ 2 * t ^ 2) ^ (p - 1 / 2) * U t ^ (n - 1)) t) :
    HasDerivAt (fun x => x * (d + e * x ^ 2) ^ p * U x ^ n * (2 * p + 1)⁻¹ +
      2 * d * p * (2 * p + 1)⁻¹ * Φ₁ x - s * b * c * n * (2 * p + 1)⁻¹ *
        ((d + e * x ^ 2) ^ p * ((1 + σ * c ^ 2 * x ^ 2) ^ p)⁻¹) * Φ₂ x)
      ((d + e * t ^ 2) ^ p * U t ^ n) t := by
  have eW : ∀ x : ℝ, d + e * x ^ 2 = d * (1 + σ * c ^ 2 * x ^ 2) := fun x => by rw [he]; ring
  simp only [eW] at h₁ ⊢
  refine ((((hasDerivAt_weighted_power hr.self_of_nhds hd hp hU hU0 h₁ h₂).const_mul
    (2 * p + 1)⁻¹).congr_of_eventuallyEq ?_).congr_deriv ?_)
  · filter_upwards [hr] with x hx
    have hQ := (Real.rpow_pos_of_pos hx p).ne'
    rw [mul_rpow_of hp hx, mul_inv_cancel_right₀ hQ]
    ring
  · rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]

/-- The rule that raises `p`. -/
theorem weighted_power_up {b c d e n p s σ t : ℝ} {U Φ₁ Φ₂ : ℝ → ℝ}
    (he : e = σ * c ^ 2 * d) (hr : ∀ᶠ x in 𝓝 t, 0 < 1 + σ * c ^ 2 * x ^ 2) (hd : d ≠ 0)
    (hp : 0 < d ∨ ∃ k : ℤ, p = k) (h0 : p + 1 ≠ 0)
    (hU : HasDerivAt U (s * b * c * (√(1 + σ * c ^ 2 * t ^ 2))⁻¹) t) (hU0 : U t ≠ 0)
    (h₁ : HasDerivAt Φ₁ ((d + e * t ^ 2) ^ (p + 1) * U t ^ n) t)
    (h₂ : HasDerivAt Φ₂ (t * (1 + σ * c ^ 2 * t ^ 2) ^ (p + 1 / 2) * U t ^ (n - 1)) t) :
    HasDerivAt (fun x => -(x * (d + e * x ^ 2) ^ (p + 1) * U x ^ n * (2 * d * (p + 1))⁻¹) +
      (2 * p + 3) * (2 * d * (p + 1))⁻¹ * Φ₁ x + s * b * c * n * (2 * (p + 1))⁻¹ *
        ((d + e * x ^ 2) ^ p * ((1 + σ * c ^ 2 * x ^ 2) ^ p)⁻¹) * Φ₂ x)
      ((d + e * t ^ 2) ^ p * U t ^ n) t := by
  have eW : ∀ x : ℝ, d + e * x ^ 2 = d * (1 + σ * c ^ 2 * x ^ 2) := fun x => by rw [he]; ring
  simp only [eW] at h₁ ⊢
  have hr0 := hr.self_of_nhds
  have hW0 := mul_ne_zero hd hr0.ne'
  have hp' : 0 < d ∨ ∃ k : ℤ, p + 1 = k := hp.imp_right fun ⟨k, hk⟩ => ⟨k + 1, by push_cast; rw [hk]⟩
  have h₂' : HasDerivAt Φ₂ (t * (1 + σ * c ^ 2 * t ^ 2) ^ (p + 1 - 1 / 2) * U t ^ (n - 1)) t := by
    rwa [show p + 1 - 1 / 2 = p + 1 / 2 by ring]
  have hL : HasDerivAt (fun x => ((d * (1 + σ * c ^ 2 * t ^ 2)) ^ p * U t ^ n) * x)
      ((d * (1 + σ * c ^ 2 * t ^ 2)) ^ (p + 1 - 1) * U t ^ n) t := by
    rw [add_sub_cancel_right]
    simpa using (hasDerivAt_id' t).const_mul ((d * (1 + σ * c ^ 2 * t ^ 2)) ^ p * U t ^ n)
  have main := (((hasDerivAt_weighted_power hr0 hd hp' hU hU0 hL h₂').sub
    (hL.const_mul (2 * d * (p + 1)))).const_mul (-(2 * d * (p + 1))⁻¹)).add
      (h₁.const_mul ((2 * p + 3) * (2 * d * (p + 1))⁻¹))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hr] with x hx
    have hQ := (Real.rpow_pos_of_pos hx p).ne'
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [mul_rpow_of hp hx, mul_inv_cancel_right₀ hQ, Real.rpow_add_one hd]
    field_simp
    ring
  · rw [add_sub_cancel_right]
    field_simp
    ring

/-- A power is defined for the exponent `q` if it is for `p`, and `q - p` is an integer. -/
theorem powDefined_shift {v p q : ℝ} (j : ℤ) (h : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, p = k)
    (hq : q = p + j) : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, q = k :=
  h.imp_right fun ⟨h, k, hk⟩ => ⟨h, k + j, by rw [hq, hk]; push_cast; ring⟩

/-- Where `arcsin (c x)` (or `arccos (c x)`) is defined near `t`, `-1 < c t < 1`. -/
theorem arcsin_mem_of_near {c t : ℝ} (h : ∀ᶠ w in 𝓝 t, -1 ≤ c * w ∧ c * w ≤ 1) :
    -1 < c * t ∧ c * t < 1 := by
  refine ⟨?_, lt_one_of_ev (h.mono fun w hw => hw.2)⟩
  have := lt_one_of_ev (c := -c) (h.mono fun w hw => by linarith [hw.1])
  linarith

/-- `arcsin (c x)` has derivative `c / √(1 - c² x²)` where `-1 < c x < 1`. -/
theorem hasDerivAt_arcsin_mul {c t : ℝ} (h : -1 < c * t ∧ c * t < 1) :
    HasDerivAt (fun w => Real.arcsin (c * w)) (c * (√(1 + -(c ^ 2 * t ^ 2)))⁻¹) t := by
  have hA := (Real.hasDerivAt_arcsin (x := c * t) (by linarith [h.1]) (by linarith [h.2])).comp t
    ((hasDerivAt_id' t).const_mul c)
  refine hA.congr_deriv ?_
  rw [mul_pow, one_div, sub_eq_add_neg]
  ring

/-- `arccos (c x)` has derivative `-c / √(1 - c² x²)` where `-1 < c x < 1`. -/
theorem hasDerivAt_arccos_mul {c t : ℝ} (h : -1 < c * t ∧ c * t < 1) :
    HasDerivAt (fun w => Real.arccos (c * w)) (-(c * (√(1 + -(c ^ 2 * t ^ 2)))⁻¹)) t := by
  have hA := (Real.hasDerivAt_arccos (x := c * t) (by linarith [h.1]) (by linarith [h.2])).comp t
    ((hasDerivAt_id' t).const_mul c)
  refine hA.congr_deriv ?_
  rw [mul_pow, one_div, sub_eq_add_neg]
  ring

end OSR.Toolkit
