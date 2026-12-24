module

public import OSR.Toolkit.WeightedInverseFunction

@[expose] public section

/-! # Integration by parts for `x^k (d + e x²)^p W^n` without a general power of `x`

`W = a + b g(c x)` for an inverse function `g`, as in `OSR.Toolkit.WeightedInverseFunction`. There the integrand has a
factor `(f x)^m`, so that `x = 0` is left out. Here it has the factor 1 or `x`, and `x = 0` is covered. Also here: the
exponents `-3/2` of `d + e x²` and `1` of `W` (then `W = 0` is covered), and a rise of `m` by 2 with a fall of `p`. -/

namespace OSR.Toolkit.InverseWeight

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
variable {W : 𝕜 → 𝕜} {d e q w t f m n p m₁ m₂ p₀ p₁ p' n₀ : 𝕜}

theorem _root_.OSR.Toolkit.three_halves_ne_cast [CharZero 𝕜] (k : ℤ) : (3 * 2⁻¹ : 𝕜) ≠ k := by
  intro h
  have h2 : (3 : 𝕜) = 2 * k := by rw [← h]; field_simp
  have h3 : (3 : ℤ) = 2 * k := by exact_mod_cast h2
  omega

section
variable (H : InverseWeight I P W d e q w t)
include H

theorem lower_p_free (hY : P.powDefined (d + e * t ^ 2) p) (hW : P.powDefined (W t) n)
    (h2 : p₀ = p - 1) (h3 : p' = p - 2⁻¹) (h4 : n₀ = n - 1) :
    HasDerivAt (fun v => v * P.pow (d + e * v ^ 2) p * P.pow (W v) n)
      ((2 * p + 1) * (P.pow (d + e * t ^ 2) p * P.pow (W t) n) -
        2 * p * d * (P.pow (d + e * t ^ 2) p₀ * P.pow (W t) n) +
        n * w * (P.pow (d + e * t ^ 2) p * (P.pow (1 + q * t ^ 2) p)⁻¹) *
          (t * P.pow (1 + q * t ^ 2) p' * P.pow (W t) n₀)) t := by
  obtain ⟨dh2, eh2⟩ := shift H.laws hY (-1) (by rw [h2]; push_cast; ring : p₀ = _)
  obtain ⟨dh4, eh4⟩ := shift H.laws hW (-1) (by rw [h4]; push_cast; ring : n₀ = _)
  refine (((hasDerivAt_id' t).fun_mul (H.slope_Y.pow H.laws hY).2).fun_mul (H.slope_W.pow H.laws hW).2).congr_deriv ?_
  beta_reduce
  rw [eh2, eh4, H.half_down h3, H.base]
  have r0 := H.root_ne
  have rs := H.laws.root_sq _ H.root
  have Q0 := H.ne
  have q0 := H.laws.alg.ne_zero _ _ (H.pow_all p)
  have W0 := H.ne_W
  have dd := H.d_ne
  simp only [zpow_neg, zpow_one]
  generalize P.pow (d * (1 + q * t ^ 2)) p = D at *
  generalize P.pow (1 + q * t ^ 2) p = E at *
  generalize P.pow (W t) n = N at *
  generalize W t = V at *
  generalize I.root (1 + q * t ^ 2) 2 = R at *
  rw [← rs]
  field_simp
  rw [rs]
  ring

theorem raise_p_free (hY : P.powDefined (d + e * t ^ 2) p) (hW : P.powDefined (W t) n)
    (h2 : p₁ = p + 1) (h3 : p' = p + 2⁻¹) (h4 : n₀ = n - 1) :
    HasDerivAt (fun v => v * P.pow (d + e * v ^ 2) p₁ * P.pow (W v) n)
      ((2 * p + 3) * (P.pow (d + e * t ^ 2) p₁ * P.pow (W t) n) -
        2 * (p + 1) * d * (P.pow (d + e * t ^ 2) p * P.pow (W t) n) +
        n * w * d * (P.pow (d + e * t ^ 2) p * (P.pow (1 + q * t ^ 2) p)⁻¹) *
          (t * P.pow (1 + q * t ^ 2) p' * P.pow (W t) n₀)) t := by
  obtain ⟨dh2, eh2⟩ := shift H.laws hY 1 (by rw [h2]; push_cast; ring : p₁ = _)
  obtain ⟨dh4, eh4⟩ := shift H.laws hW (-1) (by rw [h4]; push_cast; ring : n₀ = _)
  refine (((hasDerivAt_id' t).fun_mul (H.slope_Y.pow H.laws dh2).2).fun_mul (H.slope_W.pow H.laws hW).2).congr_deriv ?_
  beta_reduce
  rw [eh2, eh4, H.half_up h3, H.base]
  have r0 := H.root_ne
  have rs := H.laws.root_sq _ H.root
  have Q0 := H.ne
  have q0 := H.laws.alg.ne_zero _ _ (H.pow_all p)
  have W0 := H.ne_W
  have dd := H.d_ne
  simp only [h2, zpow_neg, zpow_one]
  generalize P.pow (d * (1 + q * t ^ 2)) p = D at *
  generalize P.pow (1 + q * t ^ 2) p = E at *
  generalize P.pow (W t) n = N at *
  generalize W t = V at *
  generalize I.root (1 + q * t ^ 2) 2 = R at *
  rw [← rs]
  field_simp
  rw [rs]
  ring

/-- The integrand is `x (d + e x²)^p W^n`. -/
theorem raise_p_x (hY : P.powDefined (d + e * t ^ 2) p) (hW : P.powDefined (W t) n)
    (h2 : p₁ = p + 1) (h3 : p' = p + 2⁻¹) (h4 : n₀ = n - 1) :
    HasDerivAt (fun v => P.pow (d + e * v ^ 2) p₁ * P.pow (W v) n)
      (2 * e * (p + 1) * (t * P.pow (d + e * t ^ 2) p * P.pow (W t) n) +
        n * w * d * (P.pow (d + e * t ^ 2) p * (P.pow (1 + q * t ^ 2) p)⁻¹) *
          (P.pow (1 + q * t ^ 2) p' * P.pow (W t) n₀)) t := by
  obtain ⟨dh2, eh2⟩ := shift H.laws hY 1 (by rw [h2]; push_cast; ring : p₁ = _)
  obtain ⟨dh4, eh4⟩ := shift H.laws hW (-1) (by rw [h4]; push_cast; ring : n₀ = _)
  refine ((H.slope_Y.pow H.laws dh2).2.fun_mul (H.slope_W.pow H.laws hW).2).congr_deriv ?_
  beta_reduce
  rw [eh2, eh4, H.half_up h3, H.base]
  have r0 := H.root_ne
  have rs := H.laws.root_sq _ H.root
  have Q0 := H.ne
  have q0 := H.laws.alg.ne_zero _ _ (H.pow_all p)
  have W0 := H.ne_W
  have dd := H.d_ne
  have he := H.scale
  simp only [h2, zpow_neg, zpow_one]
  generalize P.pow (d * (1 + q * t ^ 2)) p = D at *
  generalize P.pow (1 + q * t ^ 2) p = E at *
  generalize P.pow (W t) n = N at *
  generalize W t = V at *
  generalize I.root (1 + q * t ^ 2) 2 = R at *
  rw [he, ← rs]
  field_simp

/-- The power of `x` rises by 2, and the power of `d + e x²` falls. -/
theorem raise_m_lower_p (hx : P.powDefined (f * t) m) (hY : P.powDefined (d + e * t ^ 2) p)
    (hW : P.powDefined (W t) n) (h1 : m₁ = m + 1) (h5 : m₂ = m + 2) (h2 : p₀ = p - 1) (h3 : p' = p - 2⁻¹)
    (h4 : n₀ = n - 1) :
    HasDerivAt (fun v => P.pow (f * v) m₁ * P.pow (d + e * v ^ 2) p * P.pow (W v) n)
      (f * (m + 1) * (P.pow (f * t) m * P.pow (d + e * t ^ 2) p * P.pow (W t) n) +
        2 * e * p * f⁻¹ * (P.pow (f * t) m₂ * P.pow (d + e * t ^ 2) p₀ * P.pow (W t) n) +
        n * w * (P.pow (d + e * t ^ 2) p * (P.pow (1 + q * t ^ 2) p)⁻¹) *
          (P.pow (f * t) m₁ * P.pow (1 + q * t ^ 2) p' * P.pow (W t) n₀)) t := by
  have x0 := H.laws.pow.ne_zero _ _ hx
  have t0 : t ≠ 0 := right_ne_zero_of_mul x0
  have f0 : f ≠ 0 := left_ne_zero_of_mul x0
  obtain ⟨dh1, eh1⟩ := shift H.laws hx 1 (by rw [h1]; push_cast; ring : m₁ = _)
  obtain ⟨dh5, eh5⟩ := shift H.laws hx 2 (by rw [h5]; push_cast; ring : m₂ = _)
  obtain ⟨dh2, eh2⟩ := shift H.laws hY (-1) (by rw [h2]; push_cast; ring : p₀ = _)
  obtain ⟨dh4, eh4⟩ := shift H.laws hW (-1) (by rw [h4]; push_cast; ring : n₀ = _)
  refine (((((slope_x f0 t0).pow H.laws dh1).mul (H.slope_Y.pow H.laws hY)).mul (H.slope_W.pow H.laws hW))).2.congr_deriv ?_
  beta_reduce
  rw [eh1, eh5, eh2, eh4, H.half_down h3, H.base]
  have r0 := H.root_ne
  have rs := H.laws.root_sq _ H.root
  have Q0 := H.ne
  have q0 := H.laws.alg.ne_zero _ _ (H.pow_all p)
  have W0 := H.ne_W
  have dd := H.d_ne
  have he := H.scale
  simp only [h1, zpow_neg, zpow_ofNat]
  generalize P.pow (f * t) m = A at *
  generalize P.pow (d * (1 + q * t ^ 2)) p = D at *
  generalize P.pow (1 + q * t ^ 2) p = E at *
  generalize P.pow (W t) n = N at *
  generalize W t = V at *
  generalize I.root (1 + q * t ^ 2) 2 = R at *
  rw [he, ← rs]
  field_simp

/-- The exponent of `d + e x²` is `-3/2`. -/
theorem three_halves [CharZero 𝕜] (hY : P.powDefined (d + e * t ^ 2) (3 * 2⁻¹)) (hW : P.powDefined (W t) n)
    (h4 : n₀ = n - 1) :
    HasDerivAt (fun v => v * P.pow (W v) n * (I.root (d + e * v ^ 2) 2)⁻¹)
      (d * (P.pow (W t) n * (P.pow (d + e * t ^ 2) (3 * 2⁻¹))⁻¹) +
        n * w * (I.root (1 + q * t ^ 2) 2 * (I.root (d + e * t ^ 2) 2)⁻¹) *
          (t * P.pow (W t) n₀ * (1 + q * t ^ 2)⁻¹)) t := by
  obtain ⟨dh2, eh2⟩ := shift H.laws hY (-1) (by push_cast; norm_num : (2⁻¹ : 𝕜) = _)
  obtain ⟨dh4, eh4⟩ := shift H.laws hW (-1) (by rw [h4]; push_cast; ring : n₀ = _)
  have hy : I.rootDefined (d + e * t ^ 2) 2 := H.laws.root_of_half _ 2⁻¹ 1 dh2 (by norm_num)
  have k0 := (H.slope_root hy).1
  have ks := H.laws.root_sq _ hy
  refine (((hasDerivAt_id' t).fun_mul (H.slope_W.pow H.laws hW).2).fun_mul (H.slope_root hy).inv.2).congr_deriv ?_
  have h32 : P.pow (d + e * t ^ 2) (3 * 2⁻¹) = I.root (d + e * t ^ 2) 2 * (d * (1 + q * t ^ 2)) := by
    rw [← H.laws.pow_half _ H.base_ne, eh2, ← H.base, zpow_neg_one, inv_mul_cancel_right₀ H.base_ne]
  rw [h32, eh4]
  have r0 := H.root_ne
  have rs := H.laws.root_sq _ H.root
  have Q0 := H.ne
  have W0 := H.ne_W
  have dd := H.d_ne
  simp only [zpow_neg, zpow_one]
  generalize P.pow (W t) n = N at *
  generalize W t = V at *
  generalize I.root (d + e * t ^ 2) 2 = K at *
  generalize I.root (1 + q * t ^ 2) 2 = R at *
  rw [← rs]
  field_simp
  linear_combination N * V / K * rs

end

/-- `W` need not be different from 0 where its exponent is 1. -/
theorem raise_m_lower_p_one (L : Laws I P) (he : e = q * d) (hd : d ≠ 0) (hr : I.rootDefined (1 + q * t ^ 2) 2)
    (h0 : 1 + q * t ^ 2 ≠ 0) (hV : HasDerivAt W (w * (I.root (1 + q * t ^ 2) 2)⁻¹) t)
    (hx : P.powDefined (f * t) m) (hY : P.powDefined (d + e * t ^ 2) p)
    (h1 : m₁ = m + 1) (h5 : m₂ = m + 2) (h2 : p₀ = p - 1) (h3 : p' = p - 2⁻¹) :
    HasDerivAt (fun v => P.pow (f * v) m₁ * P.pow (d + e * v ^ 2) p * W v)
      (f * (m + 1) * (P.pow (f * t) m * P.pow (d + e * t ^ 2) p * W t) +
        2 * e * p * f⁻¹ * (P.pow (f * t) m₂ * P.pow (d + e * t ^ 2) p₀ * W t) +
        w * (P.pow (d + e * t ^ 2) p * (P.pow (1 + q * t ^ 2) p)⁻¹) *
          (P.pow (f * t) m₁ * P.pow (1 + q * t ^ 2) p')) t := by
  have H : InverseWeight I P (fun v => W v + (1 - W t)) d e q w t :=
    ⟨L, he, hd, hr, h0, by simp, by simpa using hV.add_const (1 - W t)⟩
  have x0 := L.pow.ne_zero _ _ hx
  have t0 : t ≠ 0 := right_ne_zero_of_mul x0
  have f0 : f ≠ 0 := left_ne_zero_of_mul x0
  obtain ⟨dh1, eh1⟩ := shift L hx 1 (by rw [h1]; push_cast; ring : m₁ = _)
  obtain ⟨dh5, eh5⟩ := shift L hx 2 (by rw [h5]; push_cast; ring : m₂ = _)
  obtain ⟨dh2, eh2⟩ := shift L hY (-1) (by rw [h2]; push_cast; ring : p₀ = _)
  refine ((((slope_x f0 t0).pow L dh1).mul (H.slope_Y.pow L hY)).2.fun_mul hV).congr_deriv ?_
  beta_reduce
  rw [eh1, eh5, eh2, H.half_down h3, H.base]
  have r0 := H.root_ne
  have q0 := L.alg.ne_zero _ _ (H.pow_all p)
  simp only [h1, zpow_neg, zpow_ofNat]
  generalize P.pow (f * t) m = A at *
  generalize P.pow (d * (1 + q * t ^ 2)) p = D at *
  generalize P.pow (1 + q * t ^ 2) p = E at *
  generalize W t = V at *
  generalize I.root (1 + q * t ^ 2) 2 = R at *
  rw [he]
  field_simp

end OSR.Toolkit.InverseWeight
