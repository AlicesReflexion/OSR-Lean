module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.FactorSlope

@[expose] public section

/-! # Integration by parts for `(f x)^m (d + e x²)^p W^n`

`W = a + b g(c x)` for an inverse function `g`, with `W' = w / √(1 + q x²)` and `e = q d`. For `arcsin` and `arccos`,
`q = -c²` and `w = ± b c`; for `arcsinh`, `q = c²` and `w = b c`. The quotient `(d + e x²)^p / (1 + q x²)^p` is
locally constant. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- What the integrand gives at a point `t`. -/
structure InverseWeight (I : Interp 𝕜) (P : PowerExt I) (W : 𝕜 → 𝕜) (d e q w t : 𝕜) : Prop where
  laws : Laws I P
  scale : e = q * d
  d_ne : d ≠ 0
  root : I.rootDefined (1 + q * t ^ 2) 2
  ne : 1 + q * t ^ 2 ≠ 0
  ne_W : W t ≠ 0
  deriv : HasDerivAt W (w * (I.root (1 + q * t ^ 2) 2)⁻¹) t

namespace InverseWeight

variable {W : 𝕜 → 𝕜} {d e q w t f m n p : 𝕜}

/-- `u^(p + j) = u^p u^j`. -/
theorem shift (L : Laws I P) {u p r : 𝕜} (h : P.powDefined u p) (j : ℤ) (hr : r = p + j) :
    P.powDefined u r ∧ P.pow u r = P.pow u p * u ^ j := by
  subst hr
  exact ⟨L.pow.shift_defined _ _ _ h, L.pow.pow_add_int _ _ _ (L.pow.ne_zero _ _ h)⟩

theorem slope_x (f0 : f ≠ 0) (t0 : t ≠ 0) : SlopeAt (fun v => f * v) t⁻¹ t :=
  ⟨mul_ne_zero f0 t0, ((hasDerivAt_id' t).const_mul f).congr_deriv (by field_simp)⟩

theorem slope_quadratic {a b : 𝕜} (h : a + b * t ^ 2 ≠ 0) :
    SlopeAt (fun v => a + b * v ^ 2) (2 * b * t * (a + b * t ^ 2)⁻¹) t :=
  ⟨h, (((hasDerivAt_pow 2 t).const_mul b).const_add a).congr_deriv (by simp; field_simp)⟩

section
variable (H : InverseWeight I P W d e q w t)
include H

theorem root_ne : I.root (1 + q * t ^ 2) 2 ≠ 0 := fun h => H.ne (by rw [← H.laws.root_sq _ H.root, h]; ring)

theorem base : d + e * t ^ 2 = d * (1 + q * t ^ 2) := by rw [H.scale]; ring

theorem base_ne : d + e * t ^ 2 ≠ 0 := H.base ▸ mul_ne_zero H.d_ne H.ne

theorem pow_all (r : 𝕜) : P.powDefined (1 + q * t ^ 2) r := H.laws.root_pow _ _ H.root H.ne

theorem half_down {r : 𝕜} (hr : r = p - 2⁻¹) :
    P.pow (1 + q * t ^ 2) r = P.pow (1 + q * t ^ 2) p * (I.root (1 + q * t ^ 2) 2)⁻¹ := by
  have h := (H.laws.alg.add _ r 2⁻¹ (H.pow_all _) (H.pow_all _)).2
  rw [H.laws.pow_half _ H.ne, show r + 2⁻¹ = p by rw [hr]; ring] at h
  rw [h, mul_inv_cancel_right₀ H.root_ne]

theorem half_up {r : 𝕜} (hr : r = p + 2⁻¹) :
    P.pow (1 + q * t ^ 2) r = P.pow (1 + q * t ^ 2) p * I.root (1 + q * t ^ 2) 2 := by
  rw [hr, (H.laws.alg.add _ p 2⁻¹ (H.pow_all _) (H.pow_all _)).2, H.laws.pow_half _ H.ne]

theorem slope_Y : SlopeAt (fun v => d + e * v ^ 2) (2 * q * t * (1 + q * t ^ 2)⁻¹) t :=
  (slope_quadratic H.base_ne).congr_slope (by
    have := H.d_ne
    have := H.ne
    rw [H.base, H.scale]
    field_simp)

theorem slope_Q : SlopeAt (fun v => 1 + q * v ^ 2) (2 * q * t * (1 + q * t ^ 2)⁻¹) t := slope_quadratic H.ne

theorem slope_W : SlopeAt W (w * (I.root (1 + q * t ^ 2) 2)⁻¹ * (W t)⁻¹) t := .of_deriv H.deriv H.ne_W

/-- The root of `1 + q x²`. -/
theorem slope_S [CharZero 𝕜] : SlopeAt (fun v => I.root (1 + q * v ^ 2) 2) (q * t * (1 + q * t ^ 2)⁻¹) t :=
  (((H.slope_Q).pow H.laws (H.pow_all 2⁻¹)).congr ((H.slope_Q.2.continuousAt.eventually_ne H.ne).mono fun _ hv =>
    (H.laws.pow_half _ hv).symm)).congr_slope (by field_simp)

/-- `(d + e x²)^p / (1 + q x²)^p` is locally constant. -/
theorem factor (hY : P.powDefined (d + e * t ^ 2) p) :
    HasDerivAt (fun v => P.pow (d + e * v ^ 2) p * (P.pow (1 + q * v ^ 2) p)⁻¹) 0 t :=
  ((H.slope_Y.pow H.laws hY).mul (H.slope_Q.pow H.laws (H.pow_all p)).inv).deriv_zero (by ring)

end

/-! ### The derivatives of the boundary terms

`F = (f x)^m (d + e x²)^p W^n`, `φ = (d + e x²)^p / (1 + q x²)^p`. -/

section
variable {m₀ m₁ m₂ p₀ p₁ p' n₀ n₁ : 𝕜} (H : InverseWeight I P W d e q w t)
include H

theorem lower_p (hx : P.powDefined (f * t) m) (hY : P.powDefined (d + e * t ^ 2) p) (hW : P.powDefined (W t) n)
    (h1 : m₁ = m + 1) (h2 : p₀ = p - 1) (h3 : p' = p - 2⁻¹) (h4 : n₀ = n - 1) :
    HasDerivAt (fun v => P.pow (f * v) m₁ * P.pow (d + e * v ^ 2) p * P.pow (W v) n)
      (f * (m + 2 * p + 1) * (P.pow (f * t) m * P.pow (d + e * t ^ 2) p * P.pow (W t) n) -
        2 * f * p * d * (P.pow (f * t) m * P.pow (d + e * t ^ 2) p₀ * P.pow (W t) n) +
        n * w * (P.pow (d + e * t ^ 2) p * (P.pow (1 + q * t ^ 2) p)⁻¹) *
          (P.pow (f * t) m₁ * P.pow (1 + q * t ^ 2) p' * P.pow (W t) n₀)) t := by
  have x0 := H.laws.pow.ne_zero _ _ hx
  have t0 : t ≠ 0 := right_ne_zero_of_mul x0
  have f0 : f ≠ 0 := left_ne_zero_of_mul x0
  obtain ⟨dh1, eh1⟩ := shift H.laws hx 1 (by rw [h1]; push_cast; ring : m₁ = _)
  obtain ⟨dh2, eh2⟩ := shift H.laws hY (-1) (by rw [h2]; push_cast; ring : p₀ = _)
  obtain ⟨dh4, eh4⟩ := shift H.laws hW (-1) (by rw [h4]; push_cast; ring : n₀ = _)
  refine (((((slope_x f0 t0).pow H.laws dh1).mul (H.slope_Y.pow H.laws hY)).mul (H.slope_W.pow H.laws hW))).2.congr_deriv ?_
  beta_reduce
  rw [eh1, eh2, eh4, H.half_down h3, H.base]
  have r0 := H.root_ne
  have rs := H.laws.root_sq _ H.root
  have Q0 := H.ne
  have q0 := H.laws.alg.ne_zero _ _ (H.pow_all p)
  have W0 := H.ne_W
  have dd := H.d_ne
  simp only [h1, zpow_neg, zpow_ofNat]
  generalize P.pow (f * t) m = A at *
  generalize P.pow (d * (1 + q * t ^ 2)) p = D at *
  generalize P.pow (1 + q * t ^ 2) p = E at *
  generalize P.pow (W t) n = N at *
  generalize W t = V at *
  generalize I.root (1 + q * t ^ 2) 2 = R at *
  have hq : q = (R ^ 2 - 1) / t ^ 2 := by rw [rs]; field_simp; ring
  rw [← rs, hq]
  field_simp
  ring

theorem raise_p (hx : P.powDefined (f * t) m) (hY : P.powDefined (d + e * t ^ 2) p) (hW : P.powDefined (W t) n)
    (h1 : m₁ = m + 1) (h2 : p₁ = p + 1) (h3 : p' = p + 2⁻¹) (h4 : n₀ = n - 1) :
    HasDerivAt (fun v => P.pow (f * v) m₁ * P.pow (d + e * v ^ 2) p₁ * P.pow (W v) n)
      (f * (m + 2 * p + 3) * (P.pow (f * t) m * P.pow (d + e * t ^ 2) p₁ * P.pow (W t) n) -
        2 * f * (p + 1) * d * (P.pow (f * t) m * P.pow (d + e * t ^ 2) p * P.pow (W t) n) +
        n * w * d * (P.pow (d + e * t ^ 2) p * (P.pow (1 + q * t ^ 2) p)⁻¹) *
          (P.pow (f * t) m₁ * P.pow (1 + q * t ^ 2) p' * P.pow (W t) n₀)) t := by
  have x0 := H.laws.pow.ne_zero _ _ hx
  have t0 : t ≠ 0 := right_ne_zero_of_mul x0
  have f0 : f ≠ 0 := left_ne_zero_of_mul x0
  obtain ⟨dh1, eh1⟩ := shift H.laws hx 1 (by rw [h1]; push_cast; ring : m₁ = _)
  obtain ⟨dh2, eh2⟩ := shift H.laws hY 1 (by rw [h2]; push_cast; ring : p₁ = _)
  obtain ⟨dh4, eh4⟩ := shift H.laws hW (-1) (by rw [h4]; push_cast; ring : n₀ = _)
  refine (((((slope_x f0 t0).pow H.laws dh1).mul (H.slope_Y.pow H.laws dh2)).mul (H.slope_W.pow H.laws hW))).2.congr_deriv ?_
  beta_reduce
  rw [eh1, eh2, eh4, H.half_up h3, H.base]
  have r0 := H.root_ne
  have rs := H.laws.root_sq _ H.root
  have Q0 := H.ne
  have q0 := H.laws.alg.ne_zero _ _ (H.pow_all p)
  have W0 := H.ne_W
  have dd := H.d_ne
  simp only [h1, h2, zpow_neg, zpow_ofNat]
  generalize P.pow (f * t) m = A at *
  generalize P.pow (d * (1 + q * t ^ 2)) p = D at *
  generalize P.pow (1 + q * t ^ 2) p = E at *
  generalize P.pow (W t) n = N at *
  generalize W t = V at *
  generalize I.root (1 + q * t ^ 2) 2 = R at *
  have hq : q = (R ^ 2 - 1) / t ^ 2 := by rw [rs]; field_simp; ring
  rw [← rs, hq]
  field_simp
  ring

theorem raise_m (hx : P.powDefined (f * t) m) (hY : P.powDefined (d + e * t ^ 2) p) (hW : P.powDefined (W t) n)
    (h1 : m₁ = m + 1) (h5 : m₂ = m + 2) (h2 : p₁ = p + 1) (h3 : p' = p + 2⁻¹) (h4 : n₀ = n - 1) :
    HasDerivAt (fun v => P.pow (f * v) m₁ * P.pow (d + e * v ^ 2) p₁ * P.pow (W v) n)
      (f * d * (m + 1) * (P.pow (f * t) m * P.pow (d + e * t ^ 2) p * P.pow (W t) n) +
        q * d * (m + 2 * p + 3) * f⁻¹ * (P.pow (f * t) m₂ * P.pow (d + e * t ^ 2) p * P.pow (W t) n) +
        n * w * d * (P.pow (d + e * t ^ 2) p * (P.pow (1 + q * t ^ 2) p)⁻¹) *
          (P.pow (f * t) m₁ * P.pow (1 + q * t ^ 2) p' * P.pow (W t) n₀)) t := by
  have x0 := H.laws.pow.ne_zero _ _ hx
  have t0 : t ≠ 0 := right_ne_zero_of_mul x0
  have f0 : f ≠ 0 := left_ne_zero_of_mul x0
  obtain ⟨dh1, eh1⟩ := shift H.laws hx 1 (by rw [h1]; push_cast; ring : m₁ = _)
  obtain ⟨dh5, eh5⟩ := shift H.laws hx 2 (by rw [h5]; push_cast; ring : m₂ = _)
  obtain ⟨dh2, eh2⟩ := shift H.laws hY 1 (by rw [h2]; push_cast; ring : p₁ = _)
  obtain ⟨dh4, eh4⟩ := shift H.laws hW (-1) (by rw [h4]; push_cast; ring : n₀ = _)
  refine (((((slope_x f0 t0).pow H.laws dh1).mul (H.slope_Y.pow H.laws dh2)).mul (H.slope_W.pow H.laws hW))).2.congr_deriv ?_
  beta_reduce
  rw [eh1, eh5, eh2, eh4, H.half_up h3, H.base]
  have r0 := H.root_ne
  have rs := H.laws.root_sq _ H.root
  have Q0 := H.ne
  have q0 := H.laws.alg.ne_zero _ _ (H.pow_all p)
  have W0 := H.ne_W
  have dd := H.d_ne
  simp only [h1, h2, zpow_neg, zpow_ofNat]
  generalize P.pow (f * t) m = A at *
  generalize P.pow (d * (1 + q * t ^ 2)) p = D at *
  generalize P.pow (1 + q * t ^ 2) p = E at *
  generalize P.pow (W t) n = N at *
  generalize W t = V at *
  generalize I.root (1 + q * t ^ 2) 2 = R at *
  have hq : q = (R ^ 2 - 1) / t ^ 2 := by rw [rs]; field_simp; ring
  rw [← rs, hq]
  field_simp
  ring

theorem lower_m_raise_p (hx : P.powDefined (f * t) m) (hY : P.powDefined (d + e * t ^ 2) p)
    (hW : P.powDefined (W t) n) (h1 : m₁ = m - 1) (h5 : m₂ = m - 2) (h2 : p₁ = p + 1) (h3 : p' = p + 2⁻¹)
    (h4 : n₀ = n - 1) :
    HasDerivAt (fun v => P.pow (f * v) m₁ * P.pow (d + e * v ^ 2) p₁ * P.pow (W v) n)
      (f * (m - 1) * (P.pow (f * t) m₂ * P.pow (d + e * t ^ 2) p₁ * P.pow (W t) n) +
        2 * q * d * (p + 1) * f⁻¹ * (P.pow (f * t) m * P.pow (d + e * t ^ 2) p * P.pow (W t) n) +
        n * w * d * (P.pow (d + e * t ^ 2) p * (P.pow (1 + q * t ^ 2) p)⁻¹) *
          (P.pow (f * t) m₁ * P.pow (1 + q * t ^ 2) p' * P.pow (W t) n₀)) t := by
  have x0 := H.laws.pow.ne_zero _ _ hx
  have t0 : t ≠ 0 := right_ne_zero_of_mul x0
  have f0 : f ≠ 0 := left_ne_zero_of_mul x0
  obtain ⟨dh1, eh1⟩ := shift H.laws hx (-1) (by rw [h1]; push_cast; ring : m₁ = _)
  obtain ⟨dh5, eh5⟩ := shift H.laws hx (-2) (by rw [h5]; push_cast; ring : m₂ = _)
  obtain ⟨dh2, eh2⟩ := shift H.laws hY 1 (by rw [h2]; push_cast; ring : p₁ = _)
  obtain ⟨dh4, eh4⟩ := shift H.laws hW (-1) (by rw [h4]; push_cast; ring : n₀ = _)
  refine (((((slope_x f0 t0).pow H.laws dh1).mul (H.slope_Y.pow H.laws dh2)).mul (H.slope_W.pow H.laws hW))).2.congr_deriv ?_
  beta_reduce
  rw [eh1, eh5, eh2, eh4, H.half_up h3, H.base]
  have r0 := H.root_ne
  have rs := H.laws.root_sq _ H.root
  have Q0 := H.ne
  have q0 := H.laws.alg.ne_zero _ _ (H.pow_all p)
  have W0 := H.ne_W
  have dd := H.d_ne
  simp only [h1, h2, zpow_neg, zpow_ofNat]
  generalize P.pow (f * t) m = A at *
  generalize P.pow (d * (1 + q * t ^ 2)) p = D at *
  generalize P.pow (1 + q * t ^ 2) p = E at *
  generalize P.pow (W t) n = N at *
  generalize W t = V at *
  generalize I.root (1 + q * t ^ 2) 2 = R at *
  have hq : q = (R ^ 2 - 1) / t ^ 2 := by rw [rs]; field_simp; ring
  rw [← rs, hq]
  field_simp

theorem lower_m (hx : P.powDefined (f * t) m) (hY : P.powDefined (d + e * t ^ 2) p)
    (hW : P.powDefined (W t) n) (h1 : m₁ = m - 1) (h5 : m₂ = m - 2) (h2 : p₁ = p + 1) (h3 : p' = p + 2⁻¹)
    (h4 : n₀ = n - 1) :
    HasDerivAt (fun v => P.pow (f * v) m₁ * P.pow (d + e * v ^ 2) p₁ * P.pow (W v) n)
      (f * d * (m - 1) * (P.pow (f * t) m₂ * P.pow (d + e * t ^ 2) p * P.pow (W t) n) +
        q * d * (m + 2 * p + 1) * f⁻¹ * (P.pow (f * t) m * P.pow (d + e * t ^ 2) p * P.pow (W t) n) +
        n * w * d * (P.pow (d + e * t ^ 2) p * (P.pow (1 + q * t ^ 2) p)⁻¹) *
          (P.pow (f * t) m₁ * P.pow (1 + q * t ^ 2) p' * P.pow (W t) n₀)) t := by
  have x0 := H.laws.pow.ne_zero _ _ hx
  have t0 : t ≠ 0 := right_ne_zero_of_mul x0
  have f0 : f ≠ 0 := left_ne_zero_of_mul x0
  obtain ⟨dh1, eh1⟩ := shift H.laws hx (-1) (by rw [h1]; push_cast; ring : m₁ = _)
  obtain ⟨dh5, eh5⟩ := shift H.laws hx (-2) (by rw [h5]; push_cast; ring : m₂ = _)
  obtain ⟨dh2, eh2⟩ := shift H.laws hY 1 (by rw [h2]; push_cast; ring : p₁ = _)
  obtain ⟨dh4, eh4⟩ := shift H.laws hW (-1) (by rw [h4]; push_cast; ring : n₀ = _)
  refine (((((slope_x f0 t0).pow H.laws dh1).mul (H.slope_Y.pow H.laws dh2)).mul (H.slope_W.pow H.laws hW))).2.congr_deriv ?_
  beta_reduce
  rw [eh1, eh5, eh2, eh4, H.half_up h3, H.base]
  have r0 := H.root_ne
  have rs := H.laws.root_sq _ H.root
  have Q0 := H.ne
  have q0 := H.laws.alg.ne_zero _ _ (H.pow_all p)
  have W0 := H.ne_W
  have dd := H.d_ne
  simp only [h1, h2, zpow_neg, zpow_ofNat]
  generalize P.pow (f * t) m = A at *
  generalize P.pow (d * (1 + q * t ^ 2)) p = D at *
  generalize P.pow (1 + q * t ^ 2) p = E at *
  generalize P.pow (W t) n = N at *
  generalize W t = V at *
  generalize I.root (1 + q * t ^ 2) 2 = R at *
  have hq : q = (R ^ 2 - 1) / t ^ 2 := by rw [rs]; field_simp; ring
  rw [← rs, hq]
  field_simp
  ring

/-- The power of `W` rises. -/
theorem raise_n [CharZero 𝕜] (hx : P.powDefined (f * t) m) (hY : P.powDefined (d + e * t ^ 2) p)
    (hW : P.powDefined (W t) n) (h1 : m₁ = m - 1) (h5 : m₂ = m + 1) (h3 : p' = p - 2⁻¹) (h4 : n₁ = n + 1) :
    HasDerivAt (fun v => P.pow (f * v) m * I.root (1 + q * v ^ 2) 2 * P.pow (d + e * v ^ 2) p * P.pow (W v) n₁)
      (f * m * (P.pow (d + e * t ^ 2) p * (P.pow (1 + q * t ^ 2) p)⁻¹) *
          (P.pow (f * t) m₁ * P.pow (1 + q * t ^ 2) p' * P.pow (W t) n₁) +
        q * (m + 2 * p + 1) * f⁻¹ * (P.pow (d + e * t ^ 2) p * (P.pow (1 + q * t ^ 2) p)⁻¹) *
          (P.pow (f * t) m₂ * P.pow (1 + q * t ^ 2) p' * P.pow (W t) n₁) +
        (n + 1) * w * (P.pow (f * t) m * P.pow (d + e * t ^ 2) p * P.pow (W t) n)) t := by
  have x0 := H.laws.pow.ne_zero _ _ hx
  have t0 : t ≠ 0 := right_ne_zero_of_mul x0
  have f0 : f ≠ 0 := left_ne_zero_of_mul x0
  obtain ⟨dh1, eh1⟩ := shift H.laws hx (-1) (by rw [h1]; push_cast; ring : m₁ = _)
  obtain ⟨dh5, eh5⟩ := shift H.laws hx 1 (by rw [h5]; push_cast; ring : m₂ = _)
  obtain ⟨dh4, eh4⟩ := shift H.laws hW 1 (by rw [h4]; push_cast; ring : n₁ = _)
  refine (((((slope_x f0 t0).pow H.laws hx).mul H.slope_S).mul (H.slope_Y.pow H.laws hY)).mul (H.slope_W.pow H.laws dh4)).2.congr_deriv ?_
  beta_reduce
  rw [eh1, eh5, eh4, H.half_down h3, H.base]
  have r0 := H.root_ne
  have rs := H.laws.root_sq _ H.root
  have Q0 := H.ne
  have q0 := H.laws.alg.ne_zero _ _ (H.pow_all p)
  have W0 := H.ne_W
  have dd := H.d_ne
  simp only [h4, zpow_neg, zpow_ofNat]
  generalize P.pow (f * t) m = A at *
  generalize P.pow (d * (1 + q * t ^ 2)) p = D at *
  generalize P.pow (1 + q * t ^ 2) p = E at *
  generalize P.pow (W t) n = N at *
  generalize W t = V at *
  generalize I.root (1 + q * t ^ 2) 2 = R at *
  have hq : q = (R ^ 2 - 1) / t ^ 2 := by rw [rs]; field_simp; ring
  rw [← rs, hq]
  field_simp
  ring

/-- The same without a power of `x`. -/
theorem raise_n_free [CharZero 𝕜] (hY : P.powDefined (d + e * t ^ 2) p)
    (hW : P.powDefined (W t) n) (h3 : p' = p - 2⁻¹) (h4 : n₁ = n + 1) :
    HasDerivAt (fun v => I.root (1 + q * v ^ 2) 2 * P.pow (d + e * v ^ 2) p * P.pow (W v) n₁)
      (q * (2 * p + 1) * (P.pow (d + e * t ^ 2) p * (P.pow (1 + q * t ^ 2) p)⁻¹) *
          (t * P.pow (1 + q * t ^ 2) p' * P.pow (W t) n₁) +
        (n + 1) * w * (P.pow (d + e * t ^ 2) p * P.pow (W t) n)) t := by
  obtain ⟨dh4, eh4⟩ := shift H.laws hW 1 (by rw [h4]; push_cast; ring : n₁ = _)
  refine (((H.slope_S.mul (H.slope_Y.pow H.laws hY)).mul (H.slope_W.pow H.laws dh4))).2.congr_deriv ?_
  beta_reduce
  rw [eh4, H.half_down h3, H.base]
  have r0 := H.root_ne
  have rs := H.laws.root_sq _ H.root
  have Q0 := H.ne
  have q0 := H.laws.alg.ne_zero _ _ (H.pow_all p)
  have W0 := H.ne_W
  have dd := H.d_ne
  simp only [h4, zpow_ofNat]
  generalize P.pow (d * (1 + q * t ^ 2)) p = D at *
  generalize P.pow (1 + q * t ^ 2) p = E at *
  generalize P.pow (W t) n = N at *
  generalize W t = V at *
  generalize I.root (1 + q * t ^ 2) 2 = R at *
  rw [← rs]
  field_simp
  ring

/-- The root of `d + e x²`. -/
theorem slope_root [CharZero 𝕜] (hY : I.rootDefined (d + e * t ^ 2) 2) :
    SlopeAt (fun v => I.root (d + e * v ^ 2) 2) (q * t * (1 + q * t ^ 2)⁻¹) t :=
  ((H.slope_Y.pow H.laws (H.laws.root_pow _ _ hY H.base_ne)).congr
    ((H.slope_Y.2.continuousAt.eventually_ne H.base_ne).mono fun _ hv =>
      (H.laws.pow_half _ hv).symm)).congr_slope (by field_simp)

/-- `√(d + e x²) / √(1 + q x²)` is locally constant. -/
theorem factor_root [CharZero 𝕜] (hY : I.rootDefined (d + e * t ^ 2) 2) :
    HasDerivAt (fun v => I.root (d + e * v ^ 2) 2 * (I.root (1 + q * v ^ 2) 2)⁻¹) 0 t :=
  ((H.slope_root hY).mul H.slope_S.inv).deriv_zero (by ring)

theorem factor_root_inv [CharZero 𝕜] (hY : I.rootDefined (d + e * t ^ 2) 2) :
    HasDerivAt (fun v => I.root (1 + q * v ^ 2) 2 * (I.root (d + e * v ^ 2) 2)⁻¹) 0 t :=
  (H.slope_S.mul (H.slope_root hY).inv).deriv_zero (by ring)

theorem lower_root [CharZero 𝕜] (hx : P.powDefined (f * t) m) (hY : I.rootDefined (d + e * t ^ 2) 2)
    (hW : P.powDefined (W t) n) (h1 : m₁ = m + 1) (h4 : n₀ = n - 1) :
    HasDerivAt (fun v => P.pow (f * v) m₁ * I.root (d + e * v ^ 2) 2 * P.pow (W v) n)
      (f * (m + 2) * (P.pow (f * t) m * I.root (d + e * t ^ 2) 2 * P.pow (W t) n) -
        f * (I.root (d + e * t ^ 2) 2 * (I.root (1 + q * t ^ 2) 2)⁻¹) *
          (P.pow (f * t) m * P.pow (W t) n * (I.root (1 + q * t ^ 2) 2)⁻¹) +
        n * w * (I.root (d + e * t ^ 2) 2 * (I.root (1 + q * t ^ 2) 2)⁻¹) *
          (P.pow (f * t) m₁ * P.pow (W t) n₀)) t := by
  have x0 := H.laws.pow.ne_zero _ _ hx
  have t0 : t ≠ 0 := right_ne_zero_of_mul x0
  have f0 : f ≠ 0 := left_ne_zero_of_mul x0
  obtain ⟨dh1, eh1⟩ := shift H.laws hx 1 (by rw [h1]; push_cast; ring : m₁ = _)
  obtain ⟨dh4, eh4⟩ := shift H.laws hW (-1) (by rw [h4]; push_cast; ring : n₀ = _)
  refine ((((slope_x f0 t0).pow H.laws dh1).mul (H.slope_root hY)).mul (H.slope_W.pow H.laws hW)).2.congr_deriv ?_
  beta_reduce
  rw [eh1, eh4]
  have r0 := H.root_ne
  have rs := H.laws.root_sq _ H.root
  have W0 := H.ne_W
  simp only [h1, zpow_neg, zpow_one]
  generalize P.pow (f * t) m = A at *
  generalize I.root (d + e * t ^ 2) 2 = D at *
  generalize P.pow (W t) n = N at *
  generalize W t = V at *
  generalize I.root (1 + q * t ^ 2) 2 = R at *
  have hq : q = (R ^ 2 - 1) / t ^ 2 := by rw [rs]; field_simp; ring
  rw [← rs, hq]
  field_simp
  ring

/-- The power of `W` rises, for `1 / √(d + e x²)`. -/
theorem raise_n_root [CharZero 𝕜] (hx : P.powDefined (f * t) m) (hY : I.rootDefined (d + e * t ^ 2) 2)
    (hW : P.powDefined (W t) n) (h1 : m₁ = m - 1) (h4 : n₁ = n + 1) :
    HasDerivAt (fun v => P.pow (f * v) m * (I.root (1 + q * v ^ 2) 2 * (I.root (d + e * v ^ 2) 2)⁻¹) *
        P.pow (W v) n₁)
      (f * m * (I.root (1 + q * t ^ 2) 2 * (I.root (d + e * t ^ 2) 2)⁻¹) * (P.pow (f * t) m₁ * P.pow (W t) n₁) +
        (n + 1) * w * (P.pow (f * t) m * P.pow (W t) n * (I.root (d + e * t ^ 2) 2)⁻¹)) t := by
  have x0 := H.laws.pow.ne_zero _ _ hx
  have t0 : t ≠ 0 := right_ne_zero_of_mul x0
  have f0 : f ≠ 0 := left_ne_zero_of_mul x0
  obtain ⟨dh1, eh1⟩ := shift H.laws hx (-1) (by rw [h1]; push_cast; ring : m₁ = _)
  obtain ⟨dh4, eh4⟩ := shift H.laws hW 1 (by rw [h4]; push_cast; ring : n₁ = _)
  refine ((((slope_x f0 t0).pow H.laws hx).2.fun_mul (H.factor_root_inv hY)).fun_mul
    (H.slope_W.pow H.laws dh4).2).congr_deriv ?_
  beta_reduce
  rw [eh1, eh4]
  have r0 := H.root_ne
  have W0 := H.ne_W
  simp only [h4, zpow_neg, zpow_one]
  generalize I.root (1 + q * t ^ 2) 2 = R at *
  field_simp
  ring

end

end InverseWeight

/-- `d + e x²` with `e = -c² d` is not 0 where `arcsin(c x)` is defined around the point. -/
theorem _root_.OSR.FractionalPower.InvCalc.quadratic_ne (ic : InvCalc I) {c d e t : 𝕜} (he : c ^ 2 * d + e = 0)
    (d0 : d ≠ 0) (hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (c * v)) : d + e * t ^ 2 ≠ 0 := by
  have h0 : 1 - (c * t) ^ 2 ≠ 0 := by
    by_cases c0 : c = 0
    · simp [c0]
    · exact ic.arcsin_ne _ c t hN (by simpa using (hasDerivAt_id' t).const_mul c) c0
  rw [show d + e * t ^ 2 = d * (1 - (c * t) ^ 2) by linear_combination t ^ 2 * he]
  exact mul_ne_zero d0 h0

/-- The weight for `W = a + b arcsin(c x)`. -/
theorem InverseWeight.arcsin (L : Laws I P) (ic : InvCalc I) {a b c d e t : 𝕜} (he : c ^ 2 * d + e = 0)
    (hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (c * v)) (hY : d + e * t ^ 2 ≠ 0)
    (hW : a + b * I.fn .arcsin (c * t) ≠ 0) :
    InverseWeight I P (fun v => a + b * I.fn .arcsin (c * v)) d e (-1 * c ^ 2) (b * c) t := by
  have he' : e = -1 * c ^ 2 * d := by linear_combination he
  have hr : (1 : 𝕜) + -1 * c ^ 2 * t ^ 2 = 1 - (c * t) ^ 2 := by ring
  have h0 : 1 - (c * t) ^ 2 ≠ 0 := by
    by_cases c0 : c = 0
    · simp [c0]
    · exact ic.arcsin_ne _ c t hN (by simpa using (hasDerivAt_id' t).const_mul c) c0
  refine ⟨L, he', ?_, hr ▸ ic.arcsin_root _ hN.self_of_nhds, hr ▸ h0, hW, ?_⟩
  · rintro rfl
    exact hY (by rw [he']; ring)
  · rw [hr]
    exact (((ic.arcsin _ hN.self_of_nhds h0).comp t ((hasDerivAt_id' t).const_mul c)).const_mul b
      |>.const_add a).congr_deriv (by ring)

/-- The weight for `W = a + b arccos(c x)`. -/
theorem InverseWeight.arccos (L : Laws I P) (ic : InvCalc I) {a b c d e t : 𝕜} (he : c ^ 2 * d + e = 0)
    (hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (c * v)) (hY : d + e * t ^ 2 ≠ 0)
    (hW : a + b * I.fn .arccos (c * t) ≠ 0) :
    InverseWeight I P (fun v => a + b * I.fn .arccos (c * v)) d e (-1 * c ^ 2) (-(b * c)) t := by
  have he' : e = -1 * c ^ 2 * d := by linear_combination he
  have hr : (1 : 𝕜) + -1 * c ^ 2 * t ^ 2 = 1 - (c * t) ^ 2 := by ring
  replace hN := hN.mono fun v hv => (ic.arccos_iff _).1 hv
  have h0 : 1 - (c * t) ^ 2 ≠ 0 := by
    by_cases c0 : c = 0
    · simp [c0]
    · exact ic.arcsin_ne _ c t hN (by simpa using (hasDerivAt_id' t).const_mul c) c0
  refine ⟨L, he', ?_, hr ▸ ic.arcsin_root _ hN.self_of_nhds, hr ▸ h0, hW, ?_⟩
  · rintro rfl
    exact hY (by rw [he']; ring)
  · rw [hr]
    exact (((ic.arccos _ hN.self_of_nhds h0).comp t ((hasDerivAt_id' t).const_mul c)).const_mul b
      |>.const_add a).congr_deriv (by ring)

/-- The weight for `W = a + b arcsinh(c x)`. -/
theorem InverseWeight.arcsinh (L : Laws I P) (ic : InvCalc I) {a b c d e t : 𝕜} (he : e = c ^ 2 * d)
    (hN : I.fnDefined .arcsinh (c * t)) (hY : d + e * t ^ 2 ≠ 0) (hW : a + b * I.fn .arcsinh (c * t) ≠ 0) :
    InverseWeight I P (fun v => a + b * I.fn .arcsinh (c * v)) d e (c ^ 2) (b * c) t := by
  have hr : (1 : 𝕜) + c ^ 2 * t ^ 2 = 1 + (c * t) ^ 2 := by ring
  obtain ⟨h1, h2⟩ := ic.arcsinh_root _ hN
  refine ⟨L, he, ?_, hr ▸ h1, hr ▸ h2, hW, ?_⟩
  · rintro rfl
    exact hY (by rw [he]; ring)
  · rw [hr]
    exact (((ic.arcsinh _ hN).comp t ((hasDerivAt_id' t).const_mul c)).const_mul b
      |>.const_add a).congr_deriv (by ring)

end OSR.Toolkit
