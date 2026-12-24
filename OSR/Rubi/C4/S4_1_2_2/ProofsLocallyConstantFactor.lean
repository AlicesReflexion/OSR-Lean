module

public import OSR.Rubi.C4.S4_1_2_2.Stated
public import OSR.Rubi.C4.S4_1_2_2.Stated2
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 4.1.2.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S4_1_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule10_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule10] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "p" = p at *
  obtain ⟨hp, ⟨h1, h2⟩, h3⟩ := hF
  have s := L.fn.sq (e + f * x)
  have r1 := L.root_sq _ h1
  have r2 := L.root_sq _ h2
  have w0 := L.pow.ne_zero _ _ hp
  have h4 := L.pow_sub_one (p := p) w0
  have h5 := (L.dom_sub_one (p := p)).2 hp
  have n1 := L.of_root_ne h1 (left_ne_zero_of_mul h3)
  have n2 := L.of_root_ne h2 (right_ne_zero_of_mul h3)
  have k : (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) =
      a * c * I.cos (e + f * x) ^ 2 := by grind
  have l := conjugate_slope (s' := I.cos (e + f * x) * f) (w' := -I.sin (e + f * x) * f)
    (b := b) (d := d) n1 n2 (right_ne_zero_of_mul w0) k (by grind)
  have c0 := right_ne_zero_of_mul w0
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rule10_fractional_real : rule10.HoldsF .real :=
  rule10_holdsF (Laws.real)

theorem rule10_fractional_complex : rule10.HoldsF .complex :=
  rule10_holdsF (Laws.complex)

theorem rule11_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule11] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  have s := L.fn.sq (e + f * x)
  obtain ⟨q1, q2, q3, q4, ⟨_, j, hj⟩, hc⟩ := hc
  obtain ⟨⟨hp, h1⟩, h2'⟩ := hF
  have h2 : P.powDefined (c + d * I.sin (e + f * x)) m := by
    have := L.dom_add_one.2 h2'
    rwa [show n + 1 = m by linear_combination -q4] at this
  have h7 := L.pow_add_one (p := n) (L.pow.ne_zero _ _ h2)
  rw [show n + 1 = m by linear_combination -q4] at h7
  have W0 := L.pow.ne_zero _ _ hp
  have g0 := left_ne_zero_of_mul W0
  have c0' := right_ne_zero_of_mul W0
  have h8 : P.powDefined (g * I.cos (e + f * x)) (2 * m) := by
    have := L.dom_add_one.2 (L.dom_neg hp)
    rwa [show -p + 1 = 2 * m by linear_combination -q3] at this
  have h9 : P.pow (g * I.cos (e + f * x)) (2 * m) =
      (P.pow (g * I.cos (e + f * x)) p)⁻¹ * (g * I.cos (e + f * x)) := by
    have := L.pow_add_one (p := -p) W0
    rwa [show -p + 1 = 2 * m by linear_combination -q3, L.pow_neg hp] at this
  have h10 : P.powDefined (g * I.cos (e + f * x)) (2 * m + p) ∧
      P.pow (g * I.cos (e + f * x)) (2 * m + p) = g * I.cos (e + f * x) := by
    rw [show 2 * m + p = ((1 : ℤ) : 𝕜) by push_cast; linear_combination q3]
    exact ⟨L.pow.int_defined _ _ W0, by rw [L.pow.pow_int, zpow_one]⟩
  have h3 : (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) =
      a * c * I.cos (e + f * x) ^ 2 := by grind
  have h3' : (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) =
      a * c * (g ^ 2)⁻¹ * (g * I.cos (e + f * x)) ^ 2 := by rw [h3]; field_simp
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, h4⟩ := L.conjugate_square (K := K) hj h1 h2 (fun _ => h8)
    (by grind) h3'
  have l := conjugate_slope (s' := I.cos (e + f * x) * f) (w' := -I.sin (e + f * x) * f)
    (b := b) (d := d) u0 v0 c0' h3 (by grind)
  have g3 := zpow_ne_zero j g0
  rw [mul_zpow, mul_zpow, inv_zpow, ← zpow_natCast, zpow_comm, zpow_natCast] at h4
  have a1 := L.pow.pow_int a j
  have a2 := L.pow.pow_int c j
  have a3 := L.pow.int_defined a j (by grind)
  have a4 := L.pow.int_defined c j (by grind)
  have a5 := L.pow_two_mul_int (u := g) j
  have a6 := (L.dom_two_mul_int (u := g) j).2 g0
  rw [← hj] at a1 a2 a3 a4 a5 a6
  have a7 := L.alg.ne_zero _ _ d4
  have a8 := L.alg.ne_zero _ _ hp
  clear s q1 q2 h3 h3'
  have b1 := mul_inv_cancel₀ a7
  have b2 := mul_inv_cancel₀ a8
  have b3 := mul_inv_cancel₀ v0
  refine ⟨by grind, by grind, by grind, ?_⟩
  rw [h9] at h4
  rw [a1, a2, a5, h10.2, mul_inv]
  generalize P.pow (g * I.cos (e + f * x)) p = X1 at *
  generalize P.pow (g * I.cos (e + f * x)) (2 * (m + -1 * K)) = X2 at *
  generalize P.pow (a + b * I.sin (e + f * x)) (m + -1 * K) = X3 at *
  generalize P.pow (c + d * I.sin (e + f * x)) (m + -1 * K) = X4 at *
  generalize P.pow (a + b * I.sin (e + f * x)) m = X5 at *
  generalize P.pow (c + d * I.sin (e + f * x)) m = X6 at *
  generalize g * I.cos (e + f * x) = W at *
  have k1 : a ^ j * c ^ j * ((g ^ j) ^ 2)⁻¹ * (X3 * X4) * W = X5 * X6 * X2 * X1 := by
    linear_combination X1 * h4 - a ^ j * c ^ j * ((g ^ j) ^ 2)⁻¹ * (X3 * X4) * W * b2
  rw [h7] at k1
  linear_combination X2⁻¹ * (c + d * I.sin (e + f * x))⁻¹ * k1 +
    X5 * P.pow (c + d * I.sin (e + f * x)) n * X1 * (X2 * X2⁻¹ * b3 + b1)

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads], fun E _ => rule11_holdsF (Laws.realWith E)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads], fun E _ => rule11_holdsF (Laws.complexWith E)⟩

theorem rule15_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule15] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  have s := L.fn.sq (e + f * x)
  obtain ⟨q1, q2, q3, ⟨_, j, hj⟩, hc⟩ := hc
  obtain ⟨⟨hp, h1⟩, h2⟩ := hF
  have W0 := L.pow.ne_zero _ _ hp
  have g0 := left_ne_zero_of_mul W0
  have c0' := right_ne_zero_of_mul W0
  have h8 : P.powDefined (g * I.cos (e + f * x)) (2 * m) := by
    have := L.dom_sub_one.2 (L.dom_neg hp)
    rwa [show -p + -1 = 2 * m by linear_combination -q3] at this
  have h9 : P.pow (g * I.cos (e + f * x)) (2 * m) =
      (P.pow (g * I.cos (e + f * x)) p)⁻¹ * (g * I.cos (e + f * x))⁻¹ := by
    have := L.pow_sub_one (p := -p) W0
    rwa [show -p + -1 = 2 * m by linear_combination -q3, L.pow_neg hp] at this
  have h10 : P.powDefined (g * I.cos (e + f * x)) (2 * m + p) ∧
      P.pow (g * I.cos (e + f * x)) (2 * m + p) = (g * I.cos (e + f * x))⁻¹ := by
    rw [show 2 * m + p = ((-1 : ℤ) : 𝕜) by push_cast; linear_combination q3]
    exact ⟨L.pow.int_defined _ _ W0, by rw [L.pow.pow_int, zpow_neg_one]⟩
  have h3 : (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) =
      a * c * I.cos (e + f * x) ^ 2 := by grind
  have h3' : (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) =
      a * c * (g ^ 2)⁻¹ * (g * I.cos (e + f * x)) ^ 2 := by rw [h3]; field_simp
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, h4⟩ := L.conjugate_square (K := K) hj h1 h2 (fun _ => h8)
    (by grind) h3'
  have l := conjugate_slope (s' := I.cos (e + f * x) * f) (w' := -I.sin (e + f * x) * f)
    (b := b) (d := d) u0 v0 c0' h3 (by grind)
  have g3 := zpow_ne_zero j g0
  rw [mul_zpow, mul_zpow, inv_zpow, ← zpow_natCast, zpow_comm, zpow_natCast] at h4
  have a1 := L.pow.pow_int a j
  have a2 := L.pow.pow_int c j
  have a3 := L.pow.int_defined a j (by grind)
  have a4 := L.pow.int_defined c j (by grind)
  have a5 := L.pow_two_mul_int (u := g) j
  have a6 := (L.dom_two_mul_int (u := g) j).2 g0
  rw [← hj] at a1 a2 a3 a4 a5 a6
  have a7 := L.alg.ne_zero _ _ d4
  have a8 := L.alg.ne_zero _ _ hp
  clear s q1 q2 h3 h3'
  have b1 := mul_inv_cancel₀ a7
  have b2 := mul_inv_cancel₀ a8
  have b3 := mul_inv_cancel₀ v0
  refine ⟨by grind, by grind, by grind, ?_⟩
  rw [h9] at h4
  rw [a1, a2, a5, h10.2, mul_inv]
  generalize P.pow (g * I.cos (e + f * x)) p = X1 at *
  generalize P.pow (g * I.cos (e + f * x)) (2 * (m + -1 * K)) = X2 at *
  generalize P.pow (a + b * I.sin (e + f * x)) (m + -1 * K) = X3 at *
  generalize P.pow (c + d * I.sin (e + f * x)) (m + -1 * K) = X4 at *
  generalize P.pow (a + b * I.sin (e + f * x)) m = X5 at *
  generalize P.pow (c + d * I.sin (e + f * x)) m = X6 at *
  generalize g * I.cos (e + f * x) = W at *
  have k1 : a ^ j * c ^ j * ((g ^ j) ^ 2)⁻¹ * (X3 * X4) * W⁻¹ = X5 * X6 * X2 * X1 := by
    linear_combination X1 * h4 - a ^ j * c ^ j * ((g ^ j) ^ 2)⁻¹ * (X3 * X4) * W⁻¹ * b2
  linear_combination X2⁻¹ * k1 + X5 * X6 * X1 * b1

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads], fun E _ => rule15_holdsF (Laws.realWith E)⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads], fun E _ => rule15_holdsF (Laws.complexWith E)⟩

end OSR.Rubi.S4_1_2_2
