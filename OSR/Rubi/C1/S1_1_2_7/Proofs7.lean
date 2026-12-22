module

public import OSR.Rubi.C1.S1_1_2_7.Stated3
public import OSR.Toolkit.EllipticReal
public import OSR.Toolkit.Hypergeometric2F1Real
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.7: proofs (core v2 layout, docs/core-v2.md)

`∫ (c + d x)^n (a + b x^2)^p dx` for `n + 2 p + 2 = 0`, over ℝ: `a + b x^2` has the linear factors
`q + b x` and `q - b x` with `q^2 = -a b`, and `1 - z` is a multiple of their quotient. -/

namespace OSR.Rubi.S1_1_2_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 1.1.2.7 #48 for `a b < 0 < b c^2 + a d^2`, over ℝ. -/
theorem rule39_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule39_nondegenerate.heads rule39_nondegenerate .real := by
  refine ⟨hyp2F1_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have H := Hyp2F1Calc.real (by simp [rule39_nondegenerate.heads, rule39.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rule39_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_eq, pow_realWith,
    intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have hn : ∀ k : ℤ, n ≠ k := by assumption
  have hp : ∀ k : ℤ, p ≠ k := by assumption
  have hab : a * b < 0 := by assumption
  have hκ : 0 < b * c ^ 2 + a * d ^ 2 := by assumption
  have b0 : b ≠ 0 := fun h => by rw [h] at hab; simp at hab
  have hn1 : n + 1 ≠ 0 := fun h => hn (-1) (by push_cast; linarith)
  have hb : ¬NonposInt (n + 1) := nonposInt_neg fun k h => hn (k - 1) (by push_cast; linarith)
  have hA : ∀ᶠ v in 𝓝 t, 0 < c + d * v := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExt.realWith E).powDefined (c + d * v) n).mono fun v h => pos_of_powDefined h hn
  have hC : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExt.realWith E).powDefined (a + b * v ^ 2) p).mono fun v h => pos_of_powDefined h hp
  obtain rfl : n = -(2 * p + 2) := by linarith
  have hq0 : 0 < √(-(a * b)) := Real.sqrt_pos.2 (by linarith)
  have hq : √(-(a * b)) ^ 2 = -(a * b) := Real.sq_sqrt (by linarith)
  have hab' : a * b ≤ 0 := hab.le
  generalize √(-(a * b)) = q at *
  have hK : (b * c + d * q) * (b * c + -(d * q)) = b * (b * c ^ 2 + a * d ^ 2) := by
    linear_combination (-d ^ 2) * hq
  have hK0 : (b * c + d * q) * (b * c + -(d * q)) ≠ 0 := by
    rw [hK]; exact mul_ne_zero b0 hκ.ne'
  have k1 := left_ne_zero_of_mul hK0
  have k2 := right_ne_zero_of_mul hK0
  have hQ : ∀ v : ℝ, a + b * v ^ 2 = (-q + b * v) * (q + b * v) / b := fun v => by
    field_simp; linear_combination hq
  generalize e1 : b * c + d * q = K₁ at *
  generalize e2 : b * c + -(d * q) = K₂ at *
  have h : ∀ᶠ v in 𝓝 t, 0 < c + d * v ∧
      0 < a + b * v ^ 2 ∧
      -q + b * v ≠ 0 ∧
      q + b * v ≠ 0 ∧
      q + -(b * v) ≠ 0 ∧
      0 < K₁ * (q + b * v) * ((-q + b * v)⁻¹ * K₂⁻¹) ∧
      2 * b * q * (c + d * v) * ((q + -(b * v))⁻¹ * K₂⁻¹) = 1 - K₁ * (q + b * v) * ((-q + b * v)⁻¹ *
          K₂⁻¹) := by
    filter_upwards [hA, hC] with v h1 h2
    have h3 : (-q + b * v) * (q + b * v) ≠ 0 := fun h => by
      rw [hQ, h, zero_div] at h2; exact lt_irrefl _ h2
    have h4 := left_ne_zero_of_mul h3
    have h5 := right_ne_zero_of_mul h3
    have h6 : q + -(b * v) ≠ 0 := fun h => h4 (by linarith)
    refine ⟨h1, h2, h4, h5, h6, ?_, ?_⟩
    · rw [show K₁ * (q + b * v) * ((-q + b * v)⁻¹ * K₂⁻¹) = (K₁ * K₂) * ((-q + b * v) * (q + b * v)
          / b) * b /
        (K₂ * (-q + b * v)) ^ 2 by field_simp, hK, ← hQ,
        show b * (b * c ^ 2 + a * d ^ 2) * (a + b * v ^ 2) * b =
          b ^ 2 * ((b * c ^ 2 + a * d ^ 2) * (a + b * v ^ 2)) by ring]
      positivity
    · field_simp
      subst e1 e2; ring
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) ((-(2 * p + 2)) + 1) (-p) ((-(2 * p + 2))
      + 2) (2 * b * q * (c + d * v) * ((q + -(b * v))⁻¹ * K₂⁻¹))) := by
    filter_upwards [h] with v hv
    have hv1 := hv.2.2.2.2.2.1
    have hv2 := hv.2.2.2.2.2.2
    exact (hyp2F1_dom hb (by ring) (by rw [hv2]; linarith)).symm
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hBt := ht.2.2.2.2.2.1
  have hzt := ht.2.2.2.2.2.2
  casesm* _ ∧ _
  have dB : HasDerivAt (fun v => K₁ * (q + b * v) * ((-q + b * v)⁻¹ * K₂⁻¹)) (K₁ * K₂⁻¹ * (-(2 * b *
      q) / (-q + b * t) ^ 2)) t := by
    refine ((affine_deriv.const_mul _).fun_mul ((affine_deriv.fun_inv (by assumption)).mul_const
        _)).congr_deriv ?_
    field_simp
    subst e1 e2; ring
  have dY : HasDerivAt (fun v => (q + -(b * v)) * (c + d * v) ^ ((-(2 * p + 2)) + 1) * (a + b * v ^
      2) ^ p) (((-(2 * p + 2)) + 1) * (K₁ * ((c + d * t) ^ (-(2 * p + 2)) * (a + b * t ^ 2) ^ p)) +
      p * ((K₁ * K₂⁻¹ * (-(2 * b * q) / (-q + b * t) ^ 2)) / (K₁ * (q + b * t) * ((-q + b * t)⁻¹ *
      K₂⁻¹))) * ((q + -(b * t)) * (c + d * t) ^ ((-(2 * p + 2)) + 1) * (a + b * t ^ 2) ^ p)) t := by
    refine (((((hasDerivAt_id' t).const_mul b).fun_neg.const_add q).fun_mul (hasDerivAt_rpow ((-(2 *
        p + 2)) + 1) affine_deriv (by assumption))).fun_mul
      (hasDerivAt_rpow p square_deriv (by assumption))).congr_deriv ?_
    rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < c + d * t))]
    generalize (c + d * t) ^ (-(2 * p + 2)) = X, (a + b * t ^ 2) ^ p = Y
    rw [hQ t]
    generalize eA : c + d * t = A at *
    generalize eN : (-(2 * p + 2)) + 1 = N at *
    generalize eL : -q + b * t = L at *
    generalize eM : q + b * t = M at *
    generalize eO : q + -(b * t) = O at *
    field_simp
    subst e1 e2 eA eN eL eM eO; ring
  have main := hyp2F1_base_symm (p := p) (c := (-(2 * p + 2)) + 2) (z := fun v => 2 * b * q * (c + d
      * v) * ((q + -(b * v))⁻¹ * K₂⁻¹)) hb (by ring)
    (h.mono fun v hv => hv.2.2.2.2.2.2) hBt dB dY (by
      rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < c + d * t))]
      generalize (c + d * t) ^ (-(2 * p + 2)) = X, (a + b * t ^ 2) ^ p = Y
      generalize eA : c + d * t = A at *
      generalize eN : (-(2 * p + 2)) + 1 = N at *
      generalize eL : -q + b * t = L at *
      generalize eM : q + b * t = M at *
      generalize eO : q + -(b * t) = O at *
      field_simp
      subst e1 e2 eA eN eL eM eO; ring)
  refine ((main.const_mul (K₁⁻¹ * ((-(2 * p + 2)) + 1)⁻¹)).congr_of_eventuallyEq (h.mono fun v hv =>
      ?_)).congr_deriv ?_
  · have hv1 := hv.2.2.2.2.2.1
    dsimp only
    ring
  · generalize (-(2 * p + 2)) + 1 = N at *
    field_simp

end

end OSR.Rubi.S1_1_2_7
