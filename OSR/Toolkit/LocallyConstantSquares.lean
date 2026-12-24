module

public import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-!
# Factors of perfect squares and of products

The values of the locally constant factors `u ^ q / w ^ (2 q)` with `c u = w ^ 2`,
`(u v) ^ q / w ^ (2 q)` with `u v = c w ^ 2`, and `u ^ q v ^ q / z ^ q` with `z = u v`, and the
logarithmic derivatives of bases in `1 / x`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `u ^ (p - k) / (c ^ k w ^ (2 (p - k)))` with `c u = w ^ 2`, for integers `k` and `2 p`. -/
theorem Laws.square_factor (L : Laws I P) {u w c p K : 𝕜} (hK : ∃ j : ℤ, K = j)
    (hp : ∃ n : ℤ, 2 * p = n) (h : P.powDefined u p) (c0 : c ≠ 0) (e : c * u = w ^ 2) :
    u ≠ 0 ∧ w ≠ 0 ∧ P.powDefined w (2 * p) ∧ P.powDefined u (p + -1 * K) ∧
      P.powDefined c K ∧ P.powDefined w (2 * (p + -1 * K)) ∧
      P.pow u (p + -1 * K) * (P.pow c K * P.pow w (2 * (p + -1 * K)))⁻¹ * P.pow w (2 * p) =
        P.pow u p := by
  obtain ⟨j, rfl⟩ := hK
  obtain ⟨n, hn⟩ := hp
  have u0 := L.pow.ne_zero _ _ h
  have w0 : w ≠ 0 := by rintro rfl; exact mul_ne_zero c0 u0 (by rw [e]; ring)
  have d : P.powDefined w (2 * p) := hn ▸ L.pow.int_defined _ _ w0
  refine ⟨u0, w0, d, (L.defined_sub_int j).2 h, L.pow.int_defined _ _ c0,
    (L.defined_two_sub_int j).2 d, ?_⟩
  have h1 := L.alg.ne_zero _ _ d
  rw [L.pow_sub_int u0, L.pow_two_sub_int w0, L.pow.pow_int]
  have h2 : c ^ j * u ^ j = (w ^ j) ^ 2 := by
    rw [← mul_zpow, e, ← zpow_natCast, ← zpow_natCast, zpow_comm]
  have h3 := zpow_ne_zero j c0
  have h4 := zpow_ne_zero j w0
  have h5 := zpow_ne_zero j u0
  rw [← h2]
  field_simp

/-- `U ^ (m - k) V ^ (m - k) / w ^ (2 (m - k))` with `U V = c w ^ 2`, for an integer `k`. -/
theorem Laws.conjugate_square (L : Laws I P) {U V w c m K : 𝕜} {j : ℤ} (hK : K = j)
    (h1 : P.powDefined U m) (h2 : P.powDefined V m) (h3 : w ≠ 0 → P.powDefined w (2 * m))
    (_ : c ≠ 0) (e : U * V = c * w ^ 2) :
    U ≠ 0 ∧ V ≠ 0 ∧ w ≠ 0 ∧ P.powDefined w (2 * m) ∧ P.powDefined U (m + -1 * K) ∧
      P.powDefined V (m + -1 * K) ∧ P.powDefined w (2 * (m + -1 * K)) ∧
      c ^ j * (P.pow U (m + -1 * K) * P.pow V (m + -1 * K)) * P.pow w (2 * m) =
        P.pow U m * P.pow V m * P.pow w (2 * (m + -1 * K)) := by
  subst hK
  have u0 := L.pow.ne_zero _ _ h1
  have v0 := L.pow.ne_zero _ _ h2
  have w0 : w ≠ 0 := by rintro rfl; exact mul_ne_zero u0 v0 (by rw [e]; ring)
  have d := h3 w0
  refine ⟨u0, v0, w0, d, (L.defined_sub_int j).2 h1, (L.defined_sub_int j).2 h2,
    (L.defined_two_sub_int j).2 d, ?_⟩
  rw [L.pow_sub_int u0, L.pow_sub_int v0, L.pow_two_sub_int w0]
  have h4 : U ^ j * V ^ j = c ^ j * (w ^ j) ^ 2 := by
    rw [← mul_zpow, e, mul_zpow, ← zpow_natCast, ← zpow_natCast, zpow_comm]
  have := zpow_ne_zero j u0
  have := zpow_ne_zero j v0
  have := zpow_ne_zero j w0
  field_simp
  linear_combination -(P.pow U m * P.pow V m * P.pow w (2 * m)) * h4

/-- `c ^ (m + 1/2) w w ^ (2 m) / (√U √V) = U ^ m V ^ m` with `U V = c w ^ 2`, for an integer
`m + 1/2`. -/
theorem Laws.conjugate_half (L : Laws I P) [CharZero 𝕜] {U V w c m : 𝕜} {j : ℤ}
    (hm : m + 1 * 2⁻¹ = j) (h1 : P.powDefined U m) (h2 : P.powDefined V m) (c0 : c ≠ 0)
    (e : U * V = c * w ^ 2) :
    U ≠ 0 ∧ V ≠ 0 ∧ w ≠ 0 ∧ I.rootDefined U 2 ∧ I.rootDefined V 2 ∧
      P.powDefined w (2 * m) ∧ P.powDefined c (m + 1 * 2⁻¹) ∧
      P.pow c (m + 1 * 2⁻¹) * w * (I.root U 2 * I.root V 2)⁻¹ * P.pow w (2 * m) =
        P.pow U m * P.pow V m := by
  have u0 := L.pow.ne_zero _ _ h1
  have v0 := L.pow.ne_zero _ _ h2
  have w0 : w ≠ 0 := by rintro rfl; exact mul_ne_zero u0 v0 (by rw [e]; ring)
  have r1 := L.root_of_half _ _ j h1 (by rw [← hm]; ring)
  have r2 := L.root_of_half _ _ j h2 (by rw [← hm]; ring)
  have hw : 2 * m = ((2 * (j - 1) + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hm
  refine ⟨u0, v0, w0, r1, r2, hw ▸ L.pow.int_defined _ _ w0, hm ▸ L.pow.int_defined _ _ c0, ?_⟩
  have n1 := L.root_ne r1 u0
  have n2 := L.root_ne r2 v0
  have s1 := L.root_sq _ r1
  have s2 := L.root_sq _ r2
  have hj : m = 2⁻¹ + ((j - 1 : ℤ) : 𝕜) := by push_cast; linear_combination hm
  rw [hm, hw, L.pow.pow_int, L.pow.pow_int, (L.half_pow (j - 1) h1 hj rfl).2,
    (L.half_pow (j - 1) h2 hj rfl).2, zpow_add₀ w0, zpow_one, zpow_mul]
  have h4 : U ^ (j - 1) * V ^ (j - 1) = c ^ (j - 1) * (w ^ (2 : ℤ)) ^ (j - 1) := by
    rw [← mul_zpow, e, mul_zpow]; norm_cast
  have h5 : c ^ j = c ^ (j - 1) * c := by rw [← zpow_add_one₀ c0]; congr 1; ring
  rw [h5]
  generalize U ^ (j - 1) = A at *
  generalize V ^ (j - 1) = B at *
  generalize c ^ (j - 1) = C at *
  generalize (w ^ (2 : ℤ)) ^ (j - 1) = W at *
  field_simp
  linear_combination -(C * W) * e - U * V * h4 - A * B * I.root V 2 ^ 2 * s1 - A * B * U * s2

/-- `√u / (c ^ (p - 1/2) w) w ^ (2 p) = u ^ p` with `c u = w ^ 2`, for an integer `p - 1/2`. -/
theorem Laws.square_half (L : Laws I P) [CharZero 𝕜] {u w c p : 𝕜} {j : ℤ}
    (hp : p + -1 * 2⁻¹ = j) (c0 : c ≠ 0) (h : P.powDefined u p) (e : c * u = w ^ 2) :
    u ≠ 0 ∧ w ≠ 0 ∧ I.rootDefined u 2 ∧ P.powDefined w (2 * p) ∧
      P.powDefined c (p + -1 * 2⁻¹) ∧
      I.root u 2 * (P.pow c (p + -1 * 2⁻¹) * w)⁻¹ * P.pow w (2 * p) = P.pow u p := by
  have u0 := L.pow.ne_zero _ _ h
  have w0 : w ≠ 0 := by rintro rfl; exact mul_ne_zero c0 u0 (by rw [e]; ring)
  have hj : p = 2⁻¹ + (j : 𝕜) := by linear_combination hp
  have hw : 2 * p = ((2 * j + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hp
  refine ⟨u0, w0, L.root_of_half _ _ (j + 1) h (by push_cast; linear_combination hp), hw ▸ L.pow.int_defined _ _ w0,
    hp ▸ L.pow.int_defined _ _ c0, ?_⟩
  rw [hp, hw, L.pow.pow_int, L.pow.pow_int, (L.half_pow j h hj rfl).2, zpow_add₀ w0, zpow_one,
    zpow_mul]
  have h4 : c ^ j * u ^ j = (w ^ (2 : ℤ)) ^ j := by rw [← mul_zpow, e]; norm_cast
  have := zpow_ne_zero j c0
  rw [← h4]
  field_simp

/-- The logarithmic derivative of `w ^ 2 / (U V)`, with `U V = C w ^ 2` and the derivatives `b s'`,
`d s'`, and `w'`. -/
theorem conjugate_slope {U V b d w s' w' C : 𝕜} [CharZero 𝕜] (u0 : U ≠ 0) (v0 : V ≠ 0) (w0 : w ≠ 0)
    (e : U * V = C * w ^ 2) (h : (b * V + d * U) * s' = 2 * C * w * w') :
    w' * w⁻¹ = 2⁻¹ * (b * s' * U⁻¹) + 2⁻¹ * (d * s' * V⁻¹) := by
  field_simp
  linear_combination 2 * w' * e - w * h

/-- `u ^ (p - k) v ^ (p - k) / z ^ (p - k) z ^ p = u ^ p v ^ p` with `z = u v`, for an integer
`k`. -/
theorem Laws.product_split (L : Laws I P) {u v z p K : 𝕜} {j : ℤ} (hK : K = j)
    (h1 : P.powDefined u p) (h2 : P.powDefined v p) (h3 : P.powDefined z p) (e : z = u * v) :
    u ≠ 0 ∧ v ≠ 0 ∧ z ≠ 0 ∧ P.powDefined u (p + -1 * K) ∧ P.powDefined v (p + -1 * K) ∧
      P.powDefined z (p + -1 * K) ∧ P.pow z (p + -1 * K) ≠ 0 ∧
      P.pow u (p + -1 * K) * P.pow v (p + -1 * K) * (P.pow z (p + -1 * K))⁻¹ * P.pow z p =
        P.pow u p * P.pow v p := by
  subst hK
  have u0 := L.pow.ne_zero _ _ h1
  have v0 := L.pow.ne_zero _ _ h2
  have z0 := L.pow.ne_zero _ _ h3
  have d := (L.defined_sub_int j).2 h3
  refine ⟨u0, v0, z0, (L.defined_sub_int j).2 h1, (L.defined_sub_int j).2 h2, d,
    L.alg.ne_zero _ _ d, ?_⟩
  rw [L.pow_sub_int u0, L.pow_sub_int v0, L.pow_sub_int z0, e, mul_zpow]
  have := zpow_ne_zero j u0
  have := zpow_ne_zero j v0
  have := L.alg.ne_zero _ _ (e ▸ h3)
  field_simp

/-- The logarithmic derivative of `(u v) ^ s / z ^ s` with `z = u v`. -/
theorem product_slope {u v z u' v' z' : 𝕜} (s : 𝕜) (u0 : u ≠ 0) (v0 : v ≠ 0) (e : z = u * v)
    (h : z' = u' * v + u * v') :
    s * (u' * u⁻¹) + s * (v' * v⁻¹) + -1 * (s * (z' * z⁻¹)) = 0 := by
  subst e h
  field_simp
  ring

/-- The logarithmic derivative of `e + d / x ^ 2`. -/
theorem inverse_square_slope {d e x : 𝕜} (x0 : x ≠ 0) (h : d + e * x ^ 2 ≠ 0) :
    e + d * (x ^ 2)⁻¹ ≠ 0 ∧ d * (-1 * (x ^ 2) ^ (-2 : ℤ) * (2 * x ^ 1)) *
      (e + d * (x ^ 2)⁻¹)⁻¹ = e * (2 * x ^ 1) * (d + e * x ^ 2)⁻¹ - 2 * x⁻¹ := by
  have e1 : e + d * (x ^ 2)⁻¹ = (d + e * x ^ 2) * (x ^ 2)⁻¹ := by field_simp; ring
  rw [e1]
  refine ⟨mul_ne_zero h (inv_ne_zero (pow_ne_zero 2 x0)), ?_⟩
  rw [zpow_neg, zpow_ofNat]
  generalize hu : d + e * x ^ 2 = u at *
  obtain rfl : d = u - e * x ^ 2 := by rw [← hu]; ring
  field_simp
  ring

/-- The logarithmic derivative of `1 + a / (b x ^ 2)`. -/
theorem inverse_binomial_slope_two {a b x : 𝕜} (x0 : x ≠ 0) (b0 : b ≠ 0)
    (h : a + b * x ^ 2 ≠ 0) :
    a * (-1 * (b * x ^ 2) ^ (-2 : ℤ) * (b * (2 * x ^ 1))) * (1 + a * (b * x ^ 2)⁻¹)⁻¹ =
      b * (2 * x ^ 1) * (a + b * x ^ 2)⁻¹ - 2 * x⁻¹ := by
  have e1 : 1 + a * (b * x ^ 2)⁻¹ = (a + b * x ^ 2) * (b * x ^ 2)⁻¹ := by field_simp; ring
  rw [e1, zpow_neg, zpow_ofNat]
  generalize hu : a + b * x ^ 2 = u at *
  obtain rfl : a = u - b * x ^ 2 := by rw [← hu]; ring
  field_simp
  ring

/-- The logarithmic derivative of `1 + a / (b x ^ 4)`. -/
theorem inverse_binomial_slope_four {a b x : 𝕜} (x0 : x ≠ 0) (b0 : b ≠ 0)
    (h : a + b * x ^ 4 ≠ 0) :
    a * (-1 * (b * x ^ 4) ^ (-2 : ℤ) * (b * (4 * x ^ 3))) * (1 + a * (b * x ^ 4)⁻¹)⁻¹ =
      b * (4 * x ^ 3) * (a + b * x ^ 4)⁻¹ - 4 * x⁻¹ := by
  have e1 : 1 + a * (b * x ^ 4)⁻¹ = (a + b * x ^ 4) * (b * x ^ 4)⁻¹ := by field_simp; ring
  rw [e1, zpow_neg, zpow_ofNat]
  generalize hu : a + b * x ^ 4 = u at *
  obtain rfl : a = u - b * x ^ 4 := by rw [← hu]; ring
  field_simp
  ring

/-- The logarithmic derivative of `c + b / x ^ 2 + a / x ^ 4`. -/
theorem inverse_quartic_slope {a b c x : 𝕜} (x0 : x ≠ 0) (h : a + b * x ^ 2 + c * x ^ 4 ≠ 0) :
    c + b * (x ^ 2)⁻¹ + a * (x ^ 4)⁻¹ ≠ 0 ∧
      (b * (-1 * (x ^ 2) ^ (-2 : ℤ) * (2 * x ^ 1)) + a * (-1 * (x ^ 4) ^ (-2 : ℤ) * (4 * x ^ 3))) *
        (c + b * (x ^ 2)⁻¹ + a * (x ^ 4)⁻¹)⁻¹ =
      (b * (2 * x ^ 1) + c * (4 * x ^ 3)) * (a + b * x ^ 2 + c * x ^ 4)⁻¹ - 4 * x⁻¹ := by
  have e1 : c + b * (x ^ 2)⁻¹ + a * (x ^ 4)⁻¹ = (a + b * x ^ 2 + c * x ^ 4) * (x ^ 4)⁻¹ := by
    field_simp; ring
  rw [e1]
  refine ⟨mul_ne_zero h (inv_ne_zero (pow_ne_zero 4 x0)), ?_⟩
  rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
  generalize hu : a + b * x ^ 2 + c * x ^ 4 = u at *
  obtain rfl : a = u - b * x ^ 2 - c * x ^ 4 := by rw [← hu]; ring
  field_simp
  ring

theorem not_quarter {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] (m : ℕ) (h : ¬m % 4 = 0) :
    ¬∃ k : ℤ, (m : 𝕜) * 4⁻¹ = k := by
  rintro ⟨k, hk⟩
  have : (m : 𝕜) = ((k * 4 : ℤ) : 𝕜) := by push_cast; rw [← hk]; field_simp
  have : (m : ℤ) = k * 4 := by exact_mod_cast this
  omega

end OSR.Toolkit
