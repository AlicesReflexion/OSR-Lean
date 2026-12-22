module

public import OSR.Rubi.C4.S4_1_1_2.Stated3
public import OSR.Toolkit.EllipticReal
public import OSR.Toolkit.Hypergeometric2F1Real
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.2: proofs (core v2 layout, docs/core-v2.md)

`∫ (g cos u)^p (a + b sin u)^m dx` for `m + p + 1 = 0`, over ℝ: `1 - z` is
`-(a - b) (1 - sin u)/((a + b) (1 + sin u))`. -/

namespace OSR.Rubi.S4_1_1_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 4.1.1.2 #32 for `a^2 < b^2`, over ℝ. -/
theorem rule32_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule32_nondegenerate.heads rule32_nondegenerate .real := by
  refine ⟨hyp2F1_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have H := Hyp2F1Calc.real (by simp [rule32_nondegenerate.heads, rule32.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rule32_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_eq, pow_realWith,
    intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "p" =
      p at *
  casesm* _ ∧ _
  have hm : ∀ k : ℤ, m ≠ k := by assumption
  have hab : a ^ 2 < b ^ 2 := by assumption
  have g0 : g ≠ 0 := by assumption
  have f0 : f ≠ 0 := by assumption
  have hκ : 0 < (b + -a) * (a + b) := by linarith
  have k1 := left_ne_zero_of_mul hκ.ne'
  have k2 := right_ne_zero_of_mul hκ.ne'
  have hm1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linarith)
  have hb : ¬NonposInt (m + 1) := nonposInt_neg fun k h => hm (k - 1) (by push_cast; linarith)
  obtain rfl : p = -(m + 1) := by linarith
  have hC : ∀ᶠ v in 𝓝 t, 0 < g * Real.cos (e + f * v) := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExt.realWith E).powDefined (g * Real.cos (e + f * v)) (-(m + 1))).mono fun v h =>
        pos_of_powDefined h (fun k h => hm (-k - 1) (by push_cast; linarith))
  have hA : ∀ᶠ v in 𝓝 t, 0 < a + b * Real.sin (e + f * v) := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExt.realWith E).powDefined (a + b * Real.sin (e + f * v)) m).mono fun v h =>
        pos_of_powDefined h hm
  have du : HasDerivAt (fun v => e + f * v) f t := affine_deriv
  have h : ∀ᶠ v in 𝓝 t, 0 < g * Real.cos (e + f * v) ∧
      0 < a + b * Real.sin (e + f * v) ∧
      0 < 1 + Real.sin (e + f * v) ∧
      0 < 1 + -Real.sin (e + f * v) ∧
      Real.cos (e + f * v) ≠ 0 ∧
      0 < (b + -a) * (1 + -Real.sin (e + f * v)) * ((1 + Real.sin (e + f * v))⁻¹ * (a + b)⁻¹) ∧
      2 * (a + b * Real.sin (e + f * v)) * ((1 + Real.sin (e + f * v))⁻¹ * (a + b)⁻¹) = 1 - (b + -a)
          * (1 + -Real.sin (e + f * v)) * ((1 + Real.sin (e + f * v))⁻¹ * (a + b)⁻¹) := by
    filter_upwards [hC, hA] with v h1 h2
    have h3 : Real.cos (e + f * v) ≠ 0 := right_ne_zero_of_mul h1.ne'
    have h4 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one (Real.sin (e + f * v))).1 (by
      have := Real.sin_sq_add_cos_sq (e + f * v)
      have := pow_pos (abs_pos.2 h3) 2
      rw [sq_abs] at this
      linarith))
    have h5 : 0 < 1 + Real.sin (e + f * v) := by linarith [h4.1]
    have h6 : 0 < 1 + -Real.sin (e + f * v) := by linarith [h4.2]
    refine ⟨h1, h2, h5, h6, h3, ?_, ?_⟩
    · rw [show (b + -a) * (1 + -Real.sin (e + f * v)) * ((1 + Real.sin (e + f * v))⁻¹ * (a + b)⁻¹) =
        (b + -a) * (a + b) * ((1 + -Real.sin (e + f * v)) * (1 + Real.sin (e + f * v))⁻¹) *
          ((a + b)⁻¹) ^ 2 by field_simp]
      positivity
    · field_simp
      ring
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) (m + 1) (-(-(m * 2⁻¹ + 1))) (m + 2) (2 *
      (a + b * Real.sin (e + f * v)) * ((1 + Real.sin (e + f * v))⁻¹ * (a + b)⁻¹))) := by
    filter_upwards [h] with v hv
    have hv1 := hv.2.2.2.2.2.1
    have hv2 := hv.2.2.2.2.2.2
    exact (hyp2F1_dom hb (by ring) (by rw [hv2]; linarith)).symm
  simp only [neg_neg] at h'
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hBt := ht.2.2.2.2.2.1
  have hzt := ht.2.2.2.2.2.2
  casesm* _ ∧ _
  have dB : HasDerivAt (fun v => (b + -a) * (1 + -Real.sin (e + f * v)) * ((1 + Real.sin (e + f *
      v))⁻¹ * (a + b)⁻¹)) ((b + -a) * (a + b)⁻¹ * (-(2 * f * Real.cos (e + f * t)) / (1 + Real.sin
      (e + f * t)) ^ 2)) t := by
    refine ((du.sin.fun_neg.const_add 1 |>.const_mul (b + -a)).fun_mul (((du.sin.const_add
        1).fun_inv (ne_of_gt (by assumption))).mul_const _)).congr_deriv ?_
    field_simp
    ring
  have dY : HasDerivAt (fun v => (g * Real.cos (e + f * v)) ^ (-(m + 1) + -1) * (a + b * Real.sin (e
      + f * v)) ^ (m + 1) *
      ((1 + Real.sin (e + f * v)) * ((a + b) * (b + -a)⁻¹))) ((m + 1) * ((g * Real.cos (e + f * t))
          ^ (-(m + 1) + -1) * (a + b * Real.sin (e + f * t)) ^ m * ((a + b) * f * Real.cos (e + f *
          t))) + (-(m * 2⁻¹ + 1)) * (((b + -a) * (a + b)⁻¹ * (-(2 * f * Real.cos (e + f * t)) / (1 +
          Real.sin (e + f * t)) ^ 2)) / ((b + -a) * (1 + -Real.sin (e + f * t)) * ((1 + Real.sin (e
          + f * t))⁻¹ * (a + b)⁻¹))) * ((g * Real.cos (e + f * t)) ^ (-(m + 1) + -1) * (a + b *
          Real.sin (e + f * t)) ^ (m + 1) *
      ((1 + Real.sin (e + f * t)) * ((a + b) * (b + -a)⁻¹)))) t := by
    refine (((hasDerivAt_rpow (-(m + 1) + -1) (du.cos.const_mul g) (by assumption)).fun_mul
        (hasDerivAt_rpow (m + 1) ((du.sin.const_mul b).const_add a) (by assumption))).fun_mul
      ((du.sin.const_add 1).mul_const _)).congr_deriv ?_
    rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < a + b * Real.sin (e + f * t)))]
    generalize (g * Real.cos (e + f * t)) ^ (-(m + 1) + -1) = X, (a + b * Real.sin (e + f * t)) ^ m
        = Y
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Real.cos (e + f * t) / (1 + Real.sin (e + f * t)) := ⟨_, rfl⟩
    have ρ0 : ρ ≠ 0 := by
      rw [hρ]; exact div_ne_zero (by assumption) (ne_of_gt (by assumption))
    have hs2 := Real.sin_sq_add_cos_sq (e + f * t)
    generalize Real.sin (e + f * t) = s at *
    generalize Real.cos (e + f * t) = c at *
    have hρ1 : 1 + ρ ^ 2 ≠ 0 := by positivity
    have w0 : 1 + s ≠ 0 := by positivity
    obtain rfl : c = ρ * (1 + s) := by rw [hρ]; field_simp
    have e3 : (1 + s) * ((1 + ρ ^ 2) * (1 + s) - 2) = 0 := by linear_combination hs2
    obtain rfl : s = 2 / (1 + ρ ^ 2) - 1 := by
      have := (mul_eq_zero.1 e3).resolve_left w0
      field_simp
      linarith
    rw [show 1 + -(2 / (1 + ρ ^ 2) - 1) = 2 * ρ ^ 2 / (1 + ρ ^ 2) by field_simp; ring,
      show 1 + (2 / (1 + ρ ^ 2) - 1) = 2 / (1 + ρ ^ 2) by ring]
    generalize eA : a + b * (2 / (1 + ρ ^ 2) - 1) = A at *
    generalize eD : a + b = D at *
    generalize eN : b + -a = N at *
    field_simp
    subst eA eD eN
    field_simp
    ring
  have main := hyp2F1_base_symm (p := (-(m * 2⁻¹ + 1))) (c := m + 2) (z := fun v => 2 * (a + b *
      Real.sin (e + f * v)) * ((1 + Real.sin (e + f * v))⁻¹ * (a + b)⁻¹)) hb (by ring)
    (h.mono fun v hv => hv.2.2.2.2.2.2) hBt dB dY (by
      rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < a + b * Real.sin (e + f * t)))]
      generalize (g * Real.cos (e + f * t)) ^ (-(m + 1) + -1) = X, (a + b * Real.sin (e + f * t)) ^
          m = Y
      field_simp
      ring)
  refine ((main.const_mul (g * ((m + 1)⁻¹ * ((a + b)⁻¹ * f⁻¹)))).congr_of_eventuallyEq (h.mono fun v
      hv => ?_)).congr_deriv ?_
  · have hv1 := hv.2.2.2.2.2.1
    dsimp only
    have hv3 := hv.2.2.1
    have hv4 := hv.2.2.2.1
    rw [neg_neg, Real.rpow_neg hv1.le, inv_inv, Real.rpow_add_one hv1.ne']
    field_simp
  · rw [show (g * Real.cos (e + f * t)) ^ (-(m + 1)) =
      (g * Real.cos (e + f * t)) ^ (-(m + 1) + -1) * (g * Real.cos (e + f * t)) by
        rw [← Real.rpow_add_one (ne_of_gt (by assumption))]; congr 1; ring]
    field_simp

end

end OSR.Rubi.S4_1_1_2
