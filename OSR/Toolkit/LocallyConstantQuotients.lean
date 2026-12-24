module

public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-! # A power of a square or a product, divided by the powers of its factors

If `c u = w ^ 2`, then `u ^ p / w ^ (2 p)` is constant wherever both powers have a value, and so is
`u ^ p / (v ^ p w ^ p)` if `u = v w`. RUBI writes these factors with the fractional part `p - k` of
`p`, where `k` is an integer. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `u ^ (p - k) / (c ^ k w ^ (2 (p - k))) w ^ (2 p) = u ^ p` with `c u = w ^ 2`. -/
theorem Laws.square_over (L : Laws I P) {u w c p K : 𝕜} {j : ℤ} (hK : K = j) (h1 : P.powDefined u p)
    (h2 : P.powDefined w (2 * p)) (c0 : c ≠ 0) (e : c * u = w ^ 2) :
    u ≠ 0 ∧ w ≠ 0 ∧ P.powDefined u (p + -1 * K) ∧ P.powDefined w (2 * (p + -1 * K)) ∧
      P.powDefined c K ∧ P.pow c K * P.pow w (2 * (p + -1 * K)) ≠ 0 ∧
      P.pow u (p + -1 * K) * (P.pow c K * P.pow w (2 * (p + -1 * K)))⁻¹ * P.pow w (2 * p) =
        P.pow u p := by
  subst hK
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ h2
  have d := (L.defined_two_sub_int j).2 h2
  refine ⟨u0, w0, (L.defined_sub_int j).2 h1, d, L.pow.int_defined _ _ c0,
    mul_ne_zero (L.alg.ne_zero _ _ (L.pow.int_defined _ _ c0)) (L.alg.ne_zero _ _ d), ?_⟩
  rw [L.pow_sub_int u0, L.pow_two_sub_int w0, L.pow.pow_int]
  have e1 : c ^ j * u ^ j = (w ^ j) ^ 2 := by
    rw [← mul_zpow, e, ← zpow_natCast, ← zpow_natCast, zpow_comm]
  have := zpow_ne_zero j u0
  have := zpow_ne_zero j w0
  have := zpow_ne_zero j c0
  have := L.alg.ne_zero _ _ h2
  field_simp
  rw [← e1]
  ring

/-- `a ^ k u ^ (p - k) / w ^ (2 (p - k)) w ^ (2 p) = u ^ p` with `u = a w ^ 2`. -/
theorem Laws.square_under (L : Laws I P) {u w a p K : 𝕜} {j : ℤ} (hK : K = j)
    (h1 : P.powDefined u p) (h2 : P.powDefined w (2 * p)) (a0 : a ≠ 0) (e : u = a * w ^ 2) :
    u ≠ 0 ∧ w ≠ 0 ∧ P.powDefined u (p + -1 * K) ∧ P.powDefined w (2 * (p + -1 * K)) ∧
      P.powDefined a K ∧ P.pow w (2 * (p + -1 * K)) ≠ 0 ∧
      P.pow a K * P.pow u (p + -1 * K) * (P.pow w (2 * (p + -1 * K)))⁻¹ * P.pow w (2 * p) =
        P.pow u p := by
  subst hK
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ h2
  have d := (L.defined_two_sub_int j).2 h2
  refine ⟨u0, w0, (L.defined_sub_int j).2 h1, d, L.pow.int_defined _ _ a0,
    L.alg.ne_zero _ _ d, ?_⟩
  rw [L.pow_sub_int u0, L.pow_two_sub_int w0, L.pow.pow_int]
  have e1 : u ^ j = a ^ j * (w ^ j) ^ 2 := by
    rw [e, mul_zpow, ← zpow_natCast, ← zpow_natCast, zpow_comm]
  have := zpow_ne_zero j u0
  have := zpow_ne_zero j w0
  have := zpow_ne_zero j a0
  have := L.alg.ne_zero _ _ h2
  field_simp
  rw [e1]
  ring

/-- `a ^ k u ^ (p - k) / (v ^ (p - k) w ^ (p - k)) v ^ p w ^ p = u ^ p` with `u = a v w`. -/
theorem Laws.product_under (L : Laws I P) {u v w a p K : 𝕜} {j : ℤ} (hK : K = j)
    (h1 : P.powDefined u p) (h2 : P.powDefined v p) (h3 : P.powDefined w p)
    (e : u = a * (v * w)) :
    u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ P.powDefined u (p + -1 * K) ∧ P.powDefined v (p + -1 * K) ∧
      P.powDefined w (p + -1 * K) ∧ P.powDefined a K ∧
      P.pow v (p + -1 * K) * P.pow w (p + -1 * K) ≠ 0 ∧
      P.pow a K * P.pow u (p + -1 * K) * (P.pow v (p + -1 * K) * P.pow w (p + -1 * K))⁻¹ *
        (P.pow v p * P.pow w p) = P.pow u p := by
  subst hK
  have u0 := L.pow.ne_zero _ _ h1
  have v0 := L.pow.ne_zero _ _ h2
  have w0 := L.pow.ne_zero _ _ h3
  have a0 : a ≠ 0 := by rintro rfl; exact u0 (by rw [e, zero_mul])
  have d2 := (L.defined_sub_int j).2 h2
  have d3 := (L.defined_sub_int j).2 h3
  refine ⟨u0, v0, w0, (L.defined_sub_int j).2 h1, d2, d3, L.pow.int_defined _ _ a0,
    mul_ne_zero (L.alg.ne_zero _ _ d2) (L.alg.ne_zero _ _ d3), ?_⟩
  rw [L.pow_sub_int u0, L.pow_sub_int v0, L.pow_sub_int w0, L.pow.pow_int]
  have e1 : u ^ j = a ^ j * (v ^ j * w ^ j) := by rw [e, mul_zpow, mul_zpow]
  have := zpow_ne_zero j u0
  have := zpow_ne_zero j v0
  have := zpow_ne_zero j w0
  have := L.alg.ne_zero _ _ h2
  have := L.alg.ne_zero _ _ h3
  field_simp
  rw [e1]
  ring

/-- The logarithmic derivatives of `u` and `w` with `c u = w ^ 2`. -/
theorem square_slope {u w u' w' c : 𝕜} (u0 : u ≠ 0) (w0 : w ≠ 0) (e : c * u = w ^ 2)
    (h : c * u' = 2 * w * w') : u' * u⁻¹ = 2 * (w' * w⁻¹) := by
  have c0 : c ≠ 0 := by rintro rfl; exact pow_ne_zero 2 w0 (by rw [← e, zero_mul])
  field_simp
  refine mul_left_cancel₀ c0 ?_
  linear_combination w * h - 2 * w' * e

/-- The logarithmic derivatives of `u` and `w` with `u = a w ^ 2`. -/
theorem square_slope_under {u w u' w' a : 𝕜} (u0 : u ≠ 0) (w0 : w ≠ 0) (e : u = a * w ^ 2)
    (h : u' = 2 * a * w * w') : u' * u⁻¹ = 2 * (w' * w⁻¹) := by
  field_simp
  linear_combination w * h - 2 * w' * e

/-- The logarithmic derivatives of `u`, `v` and `w` with `u = a v w`. -/
theorem product_slope_under {u v w u' v' w' a : 𝕜} (u0 : u ≠ 0) (v0 : v ≠ 0) (w0 : w ≠ 0)
    (e : u = a * (v * w)) (h : u' = a * (v' * w + v * w')) :
    u' * u⁻¹ = v' * v⁻¹ + w' * w⁻¹ := by
  field_simp
  linear_combination v * w * h - (v' * w + v * w') * e

/-- `x ^ n` with `n ≠ 0` varies where it has a value. -/
theorem varies_power {E : Ext ℂ} {t n : ℂ} (hn : n ≠ 0)
    (hd : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v n) :
    Varies t fun v => (PowerExt.complexWith E).pow v n :=
  (Varies.var t).pow hn hd

end OSR.Toolkit
