module

public import OSR.Rubi.C1.S1_2_1_2.Stated3
public import OSR.Toolkit.Hypergeometric2F1Real
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.EllipticRoot

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md)

`∫ (d + e x)^m (a + b x + c x^2)^p dx` for `m + 2 p + 2 = 0`, over ℝ: `1 - z` is a multiple of the
quotient of the two linear factors of the quadratic. -/

namespace OSR.Rubi.S1_2_1_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 1.2.1.2 #99 for `b^2 > 4 a c` and `c d^2 - b d e + a e^2 > 0`, over ℝ. -/
theorem listRule99_nondegenerate_v2fractional_real :
    CRule.HoldsFX listRule99_nondegenerate.heads listRule99_nondegenerate .real := by
  refine ⟨hyp2F1_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have H := Hyp2F1Calc.real (by simp [listRule99_nondegenerate.heads, listRule99.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [listRule99_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd,
      K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_eq, pow_realWith,
    intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  casesm* _ ∧ _
  have hn : ∀ k : ℤ, m ≠ k := by assumption
  have hp : ∀ k : ℤ, p ≠ k := by assumption
  have hab : 4 * (a * c) < b ^ 2 := by assumption
  have hκ : 0 < c * d ^ 2 + -(b * (d * e)) + a * e ^ 2 := by assumption
  have c0 : c ≠ 0 := by assumption
  have hn1 : m + 1 ≠ 0 := fun h => hn (-1) (by push_cast; linarith)
  have hb : ¬NonposInt (m + 1) := nonposInt_neg fun k h => hn (k - 1) (by push_cast; linarith)
  have hA : ∀ᶠ v in 𝓝 t, 0 < d + e * v := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExt.realWith E).powDefined (d + e * v) m).mono fun v h => pos_of_powDefined h hn
  have hC : ∀ᶠ v in 𝓝 t, 0 < a + b * v + c * v ^ 2 := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExt.realWith E).powDefined (a + b * v + c * v ^ 2) p).mono fun v h => pos_of_powDefined h
        hp
  obtain rfl : m = -(2 * p + 2) := by linarith
  have hq0 : 0 < √(b ^ 2 + -(4 * a * c)) := Real.sqrt_pos.2 (by linarith)
  have hq : √(b ^ 2 + -(4 * a * c)) ^ 2 = b ^ 2 + -(4 * a * c) := Real.sq_sqrt (by linarith)
  have hab' : 4 * a * c ≤ b ^ 2 := by linarith
  generalize √(b ^ 2 + -(4 * a * c)) = q at *
  have hK : (2 * c * d + -(b * e) + e * q) * (2 * c * d + -(b * e) + -(e * q)) =
      4 * c * (c * d ^ 2 + -(b * (d * e)) + a * e ^ 2) := by
    linear_combination (-e ^ 2) * hq
  have hK0 : (2 * c * d + -(b * e) + e * q) * (2 * c * d + -(b * e) + -(e * q)) ≠ 0 := by
    rw [hK]; exact mul_ne_zero (mul_ne_zero four_ne_zero c0) hκ.ne'
  have k1 := left_ne_zero_of_mul hK0
  have k2 := right_ne_zero_of_mul hK0
  have hQ : ∀ v : ℝ, a + b * v + c * v ^ 2 =
      (b + -q + 2 * c * v) * (b + q + 2 * c * v) / (4 * c) := fun v => by
    field_simp; linear_combination hq
  generalize e1 : 2 * c * d + -(b * e) + e * q = K₁ at *
  generalize e2 : 2 * c * d + -(b * e) + -(e * q) = K₂ at *
  have h : ∀ᶠ v in 𝓝 t, 0 < d + e * v ∧
      0 < a + b * v + c * v ^ 2 ∧
      b + -q + 2 * c * v ≠ 0 ∧
      b + q + 2 * c * v ≠ 0 ∧
      0 < K₁ * (b + q + 2 * c * v) * ((b + -q + 2 * c * v)⁻¹ * K₂⁻¹) ∧
      -(4 * c * q * (d + e * v) * ((b + -q + 2 * c * v)⁻¹ * K₂⁻¹)) = 1 - K₁ * (b + q + 2 * c * v) *
          ((b + -q + 2 * c * v)⁻¹ * K₂⁻¹) := by
    filter_upwards [hA, hC] with v h1 h2
    have h3 : (b + -q + 2 * c * v) * (b + q + 2 * c * v) ≠ 0 := fun h => by
      rw [hQ, h, zero_div] at h2; exact lt_irrefl _ h2
    have h4 := left_ne_zero_of_mul h3
    have h5 := right_ne_zero_of_mul h3
    refine ⟨h1, h2, h4, h5, ?_, ?_⟩
    · rw [show K₁ * (b + q + 2 * c * v) * ((b + -q + 2 * c * v)⁻¹ * K₂⁻¹) =
        (K₁ * K₂) * ((b + -q + 2 * c * v) * (b + q + 2 * c * v) / (4 * c)) * (4 * c) /
        (K₂ * (b + -q + 2 * c * v)) ^ 2 by field_simp, hK, ← hQ,
        show 4 * c * (c * d ^ 2 + -(b * (d * e)) + a * e ^ 2) * (a + b * v + c * v ^ 2) * (4 * c) =
          (4 * c) ^ 2 * ((c * d ^ 2 + -(b * (d * e)) + a * e ^ 2) * (a + b * v + c * v ^ 2)) by
              ring]
      positivity
    · generalize eL : b + -q + 2 * c * v = L at *
      field_simp
      subst e1 e2 eL; ring
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) ((-(2 * p + 2)) + 1) (-p) ((-(2 * p + 2))
      + 2) (-(4 * c * q * (d + e * v) * ((b + -q + 2 * c * v)⁻¹ * K₂⁻¹)))) := by
    filter_upwards [h] with v hv
    have hv1 := hv.2.2.2.2.1
    have hv2 := hv.2.2.2.2.2
    exact (hyp2F1_dom hb (by ring) (by rw [hv2]; linarith)).symm
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hBt := ht.2.2.2.2.1
  have hzt := ht.2.2.2.2.2
  casesm* _ ∧ _
  have dB : HasDerivAt (fun v => K₁ * (b + q + 2 * c * v) * ((b + -q + 2 * c * v)⁻¹ * K₂⁻¹)) (K₁ *
      K₂⁻¹ * (-(4 * c * q) / (b + -q + 2 * c * t) ^ 2)) t := by
    refine ((affine_deriv.const_mul _).fun_mul ((affine_deriv.fun_inv (by assumption)).mul_const
        _)).congr_deriv ?_
    field_simp
    ring
  have dY : HasDerivAt (fun v => (-(2 * c * v) + (q + -b)) * (d + e * v) ^ ((-(2 * p + 2)) + 1) * (a
      + b * v + c * v ^ 2) ^ p) (((-(2 * p + 2)) + 1) * (K₁ * ((d + e * t) ^ (-(2 * p + 2)) * (a + b
      * t + c * t ^ 2) ^ p)) + p * ((K₁ * K₂⁻¹ * (-(4 * c * q) / (b + -q + 2 * c * t) ^ 2)) / (K₁ *
      (b + q + 2 * c * t) * ((b + -q + 2 * c * t)⁻¹ * K₂⁻¹))) * ((-(2 * c * t) + (q + -b)) * (d + e
      * t) ^ ((-(2 * p + 2)) + 1) * (a + b * t + c * t ^ 2) ^ p)) t := by
    refine (((((hasDerivAt_id' t).const_mul (2 * c)).fun_neg.add_const (q + -b)).fun_mul
        (hasDerivAt_rpow ((-(2 * p + 2)) + 1) affine_deriv (by assumption))).fun_mul
      (hasDerivAt_rpow p quadratic_deriv (by assumption))).congr_deriv ?_
    rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < d + e * t))]
    generalize (d + e * t) ^ (-(2 * p + 2)) = X, (a + b * t + c * t ^ 2) ^ p = Y
    rw [hQ t]
    generalize eA : d + e * t = A at *
    generalize eN : (-(2 * p + 2)) + 1 = N at *
    generalize eL : b + -q + 2 * c * t = L at *
    generalize eM : b + q + 2 * c * t = M at *
    field_simp
    subst e1 e2 eA eN eL eM; ring
  have main := hyp2F1_base_symm (p := p) (c := (-(2 * p + 2)) + 2) (z := fun v => -(4 * c * q * (d +
      e * v) * ((b + -q + 2 * c * v)⁻¹ * K₂⁻¹))) hb (by ring)
    (h.mono fun v hv => hv.2.2.2.2.2) hBt dB dY (by
      rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < d + e * t))]
      generalize (d + e * t) ^ (-(2 * p + 2)) = X, (a + b * t + c * t ^ 2) ^ p = Y
      generalize eA : d + e * t = A at *
      generalize eN : (-(2 * p + 2)) + 1 = N at *
      generalize eL : b + -q + 2 * c * t = L at *
      generalize eM : b + q + 2 * c * t = M at *
      field_simp
      subst e1 e2 eA eN eL eM; ring)
  refine ((main.const_mul (K₁⁻¹ * ((-(2 * p + 2)) + 1)⁻¹)).congr_of_eventuallyEq (h.mono fun v hv =>
      ?_)).congr_deriv ?_
  · have hv1 := hv.2.2.2.2.1
    dsimp only
    ring
  · generalize (-(2 * p + 2)) + 1 = N at *
    field_simp

/-- RUBI release 1.2.1.2 #63 for `b^2 > 4 a c` and `c d^2 - b d e + a e^2 > 0`, over ℝ. -/
theorem rule63_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule63_nondegenerate.heads rule63_nondegenerate .real := by
  refine ⟨hyp2F1_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have H := Hyp2F1Calc.real (by simp [rule63_nondegenerate.heads, rule63.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rule63_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_eq, pow_realWith,
    intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  casesm* _ ∧ _
  have hn : ∀ k : ℤ, m ≠ k := by assumption
  have hp : ∀ k : ℤ, p ≠ k := by assumption
  have hab : 4 * (a * c) < b ^ 2 := by assumption
  have hκ : 0 < c * d ^ 2 + -(b * (d * e)) + a * e ^ 2 := by assumption
  have c0 : c ≠ 0 := by assumption
  have hn1 : m + 1 ≠ 0 := fun h => hn (-1) (by push_cast; linarith)
  have hb : ¬NonposInt (m + 1) := nonposInt_neg fun k h => hn (k - 1) (by push_cast; linarith)
  have hA : ∀ᶠ v in 𝓝 t, 0 < d + e * v := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExt.realWith E).powDefined (d + e * v) m).mono fun v h => pos_of_powDefined h hn
  have hC : ∀ᶠ v in 𝓝 t, 0 < a + b * v + c * v ^ 2 := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExt.realWith E).powDefined (a + b * v + c * v ^ 2) p).mono fun v h => pos_of_powDefined h
        hp
  obtain rfl : m = -(2 * p + 2) := by linarith
  have hq0 : 0 < √(b ^ 2 + -(4 * a * c)) := Real.sqrt_pos.2 (by linarith)
  have hq : √(b ^ 2 + -(4 * a * c)) ^ 2 = b ^ 2 + -(4 * a * c) := Real.sq_sqrt (by linarith)
  have hab' : 4 * a * c ≤ b ^ 2 := by linarith
  generalize √(b ^ 2 + -(4 * a * c)) = q at *
  have hK : (2 * c * d + -(b * e) + e * q) * (2 * c * d + -(b * e) + -(e * q)) =
      4 * c * (c * d ^ 2 + -(b * (d * e)) + a * e ^ 2) := by
    linear_combination (-e ^ 2) * hq
  have hK0 : (2 * c * d + -(b * e) + e * q) * (2 * c * d + -(b * e) + -(e * q)) ≠ 0 := by
    rw [hK]; exact mul_ne_zero (mul_ne_zero four_ne_zero c0) hκ.ne'
  have k1 := left_ne_zero_of_mul hK0
  have k2 := right_ne_zero_of_mul hK0
  have hQ : ∀ v : ℝ, a + b * v + c * v ^ 2 =
      (b + -q + 2 * c * v) * (b + q + 2 * c * v) / (4 * c) := fun v => by
    field_simp; linear_combination hq
  generalize e1 : 2 * c * d + -(b * e) + e * q = K₁ at *
  generalize e2 : 2 * c * d + -(b * e) + -(e * q) = K₂ at *
  have h : ∀ᶠ v in 𝓝 t, 0 < d + e * v ∧
      0 < a + b * v + c * v ^ 2 ∧
      b + -q + 2 * c * v ≠ 0 ∧
      b + q + 2 * c * v ≠ 0 ∧
      0 < K₁ * (b + q + 2 * c * v) * ((b + -q + 2 * c * v)⁻¹ * K₂⁻¹) ∧
      -(4 * c * q * (d + e * v) * ((b + -q + 2 * c * v)⁻¹ * K₂⁻¹)) = 1 - K₁ * (b + q + 2 * c * v) *
          ((b + -q + 2 * c * v)⁻¹ * K₂⁻¹) := by
    filter_upwards [hA, hC] with v h1 h2
    have h3 : (b + -q + 2 * c * v) * (b + q + 2 * c * v) ≠ 0 := fun h => by
      rw [hQ, h, zero_div] at h2; exact lt_irrefl _ h2
    have h4 := left_ne_zero_of_mul h3
    have h5 := right_ne_zero_of_mul h3
    refine ⟨h1, h2, h4, h5, ?_, ?_⟩
    · rw [show K₁ * (b + q + 2 * c * v) * ((b + -q + 2 * c * v)⁻¹ * K₂⁻¹) =
        (K₁ * K₂) * ((b + -q + 2 * c * v) * (b + q + 2 * c * v) / (4 * c)) * (4 * c) /
        (K₂ * (b + -q + 2 * c * v)) ^ 2 by field_simp, hK, ← hQ,
        show 4 * c * (c * d ^ 2 + -(b * (d * e)) + a * e ^ 2) * (a + b * v + c * v ^ 2) * (4 * c) =
          (4 * c) ^ 2 * ((c * d ^ 2 + -(b * (d * e)) + a * e ^ 2) * (a + b * v + c * v ^ 2)) by
              ring]
      positivity
    · generalize eL : b + -q + 2 * c * v = L at *
      field_simp
      subst e1 e2 eL; ring
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) ((-(2 * p + 2)) + 1) (-p) ((-(2 * p + 2))
      + 2) (-(4 * c * q * (d + e * v) * ((b + -q + 2 * c * v)⁻¹ * K₂⁻¹)))) := by
    filter_upwards [h] with v hv
    have hv1 := hv.2.2.2.2.1
    have hv2 := hv.2.2.2.2.2
    exact (hyp2F1_dom hb (by ring) (by rw [hv2]; linarith)).symm
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hBt := ht.2.2.2.2.1
  have hzt := ht.2.2.2.2.2
  casesm* _ ∧ _
  have dB : HasDerivAt (fun v => K₁ * (b + q + 2 * c * v) * ((b + -q + 2 * c * v)⁻¹ * K₂⁻¹)) (K₁ *
      K₂⁻¹ * (-(4 * c * q) / (b + -q + 2 * c * t) ^ 2)) t := by
    refine ((affine_deriv.const_mul _).fun_mul ((affine_deriv.fun_inv (by assumption)).mul_const
        _)).congr_deriv ?_
    field_simp
    ring
  have dY : HasDerivAt (fun v => (-(2 * c * v) + (q + -b)) * (d + e * v) ^ ((-(2 * p + 2)) + 1) * (a
      + b * v + c * v ^ 2) ^ p) (((-(2 * p + 2)) + 1) * (K₁ * ((d + e * t) ^ (-(2 * p + 2)) * (a + b
      * t + c * t ^ 2) ^ p)) + p * ((K₁ * K₂⁻¹ * (-(4 * c * q) / (b + -q + 2 * c * t) ^ 2)) / (K₁ *
      (b + q + 2 * c * t) * ((b + -q + 2 * c * t)⁻¹ * K₂⁻¹))) * ((-(2 * c * t) + (q + -b)) * (d + e
      * t) ^ ((-(2 * p + 2)) + 1) * (a + b * t + c * t ^ 2) ^ p)) t := by
    refine (((((hasDerivAt_id' t).const_mul (2 * c)).fun_neg.add_const (q + -b)).fun_mul
        (hasDerivAt_rpow ((-(2 * p + 2)) + 1) affine_deriv (by assumption))).fun_mul
      (hasDerivAt_rpow p quadratic_deriv (by assumption))).congr_deriv ?_
    rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < d + e * t))]
    generalize (d + e * t) ^ (-(2 * p + 2)) = X, (a + b * t + c * t ^ 2) ^ p = Y
    rw [hQ t]
    generalize eA : d + e * t = A at *
    generalize eN : (-(2 * p + 2)) + 1 = N at *
    generalize eL : b + -q + 2 * c * t = L at *
    generalize eM : b + q + 2 * c * t = M at *
    field_simp
    subst e1 e2 eA eN eL eM; ring
  have main := hyp2F1_base_symm (p := p) (c := (-(2 * p + 2)) + 2) (z := fun v => -(4 * c * q * (d +
      e * v) * ((b + -q + 2 * c * v)⁻¹ * K₂⁻¹))) hb (by ring)
    (h.mono fun v hv => hv.2.2.2.2.2) hBt dB dY (by
      rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < d + e * t))]
      generalize (d + e * t) ^ (-(2 * p + 2)) = X, (a + b * t + c * t ^ 2) ^ p = Y
      generalize eA : d + e * t = A at *
      generalize eN : (-(2 * p + 2)) + 1 = N at *
      generalize eL : b + -q + 2 * c * t = L at *
      generalize eM : b + q + 2 * c * t = M at *
      field_simp
      subst e1 e2 eA eN eL eM; ring)
  refine ((main.const_mul (K₁⁻¹ * ((-(2 * p + 2)) + 1)⁻¹)).congr_of_eventuallyEq (h.mono fun v hv =>
      ?_)).congr_deriv ?_
  · have hv1 := hv.2.2.2.2.1
    dsimp only
    ring
  · generalize (-(2 * p + 2)) + 1 = N at *
    field_simp

/-- RUBI 1.2.1.2 #100 for `a c < 0 < c d^2 + a e^2`, over ℝ. -/
theorem listRule100_nondegenerate_v2fractional_real :
    CRule.HoldsFX listRule100_nondegenerate.heads listRule100_nondegenerate .real := by
  refine ⟨hyp2F1_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have H := Hyp2F1Calc.real (by simp [listRule100_nondegenerate.heads, listRule100.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [listRule100_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd,
      K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_eq, pow_realWith,
    intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  have hn : ∀ k : ℤ, m ≠ k := by assumption
  have hp : ∀ k : ℤ, p ≠ k := by assumption
  have hab : a * c < 0 := by assumption
  have hκ : 0 < c * d ^ 2 + a * e ^ 2 := by assumption
  have b0 : c ≠ 0 := fun h => by rw [h] at hab; simp at hab
  have hn1 : m + 1 ≠ 0 := fun h => hn (-1) (by push_cast; linarith)
  have hb : ¬NonposInt (m + 1) := nonposInt_neg fun k h => hn (k - 1) (by push_cast; linarith)
  have hA : ∀ᶠ v in 𝓝 t, 0 < d + e * v := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExt.realWith E).powDefined (d + e * v) m).mono fun v h => pos_of_powDefined h hn
  have hC : ∀ᶠ v in 𝓝 t, 0 < a + c * v ^ 2 := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExt.realWith E).powDefined (a + c * v ^ 2) p).mono fun v h => pos_of_powDefined h hp
  obtain rfl : m = -(2 * p + 2) := by linarith
  have hq0 : 0 < √(-(a * c)) := Real.sqrt_pos.2 (by linarith)
  have hq : √(-(a * c)) ^ 2 = -(a * c) := Real.sq_sqrt (by linarith)
  have hab' : a * c ≤ 0 := hab.le
  generalize √(-(a * c)) = q at *
  have hK : (c * d + e * q) * (c * d + -(e * q)) = c * (c * d ^ 2 + a * e ^ 2) := by
    linear_combination (-e ^ 2) * hq
  have hK0 : (c * d + e * q) * (c * d + -(e * q)) ≠ 0 := by
    rw [hK]; exact mul_ne_zero b0 hκ.ne'
  have k1 := left_ne_zero_of_mul hK0
  have k2 := right_ne_zero_of_mul hK0
  have hQ : ∀ v : ℝ, a + c * v ^ 2 = (-q + c * v) * (q + c * v) / c := fun v => by
    field_simp; linear_combination hq
  generalize e1 : c * d + e * q = K₁ at *
  generalize e2 : c * d + -(e * q) = K₂ at *
  have h : ∀ᶠ v in 𝓝 t, 0 < d + e * v ∧
      0 < a + c * v ^ 2 ∧
      -q + c * v ≠ 0 ∧
      q + c * v ≠ 0 ∧
      q + -(c * v) ≠ 0 ∧
      0 < K₁ * (q + c * v) * ((-q + c * v)⁻¹ * K₂⁻¹) ∧
      2 * c * q * (d + e * v) * ((q + -(c * v))⁻¹ * K₂⁻¹) = 1 - K₁ * (q + c * v) * ((-q + c * v)⁻¹ *
          K₂⁻¹) := by
    filter_upwards [hA, hC] with v h1 h2
    have h3 : (-q + c * v) * (q + c * v) ≠ 0 := fun h => by
      rw [hQ, h, zero_div] at h2; exact lt_irrefl _ h2
    have h4 := left_ne_zero_of_mul h3
    have h5 := right_ne_zero_of_mul h3
    have h6 : q + -(c * v) ≠ 0 := fun h => h4 (by linarith)
    refine ⟨h1, h2, h4, h5, h6, ?_, ?_⟩
    · rw [show K₁ * (q + c * v) * ((-q + c * v)⁻¹ * K₂⁻¹) = (K₁ * K₂) * ((-q + c * v) * (q + c * v)
          / c) * c /
        (K₂ * (-q + c * v)) ^ 2 by field_simp, hK, ← hQ,
        show c * (c * d ^ 2 + a * e ^ 2) * (a + c * v ^ 2) * c =
          c ^ 2 * ((c * d ^ 2 + a * e ^ 2) * (a + c * v ^ 2)) by ring]
      positivity
    · field_simp
      subst e1 e2; ring
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) ((-(2 * p + 2)) + 1) (-p) ((-(2 * p + 2))
      + 2) (2 * c * q * (d + e * v) * ((q + -(c * v))⁻¹ * K₂⁻¹))) := by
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
  have dB : HasDerivAt (fun v => K₁ * (q + c * v) * ((-q + c * v)⁻¹ * K₂⁻¹)) (K₁ * K₂⁻¹ * (-(2 * c *
      q) / (-q + c * t) ^ 2)) t := by
    refine ((affine_deriv.const_mul _).fun_mul ((affine_deriv.fun_inv (by assumption)).mul_const
        _)).congr_deriv ?_
    field_simp
    subst e1 e2; ring
  have dY : HasDerivAt (fun v => (q + -(c * v)) * (d + e * v) ^ ((-(2 * p + 2)) + 1) * (a + c * v ^
      2) ^ p) (((-(2 * p + 2)) + 1) * (K₁ * ((d + e * t) ^ (-(2 * p + 2)) * (a + c * t ^ 2) ^ p)) +
      p * ((K₁ * K₂⁻¹ * (-(2 * c * q) / (-q + c * t) ^ 2)) / (K₁ * (q + c * t) * ((-q + c * t)⁻¹ *
      K₂⁻¹))) * ((q + -(c * t)) * (d + e * t) ^ ((-(2 * p + 2)) + 1) * (a + c * t ^ 2) ^ p)) t := by
    refine (((((hasDerivAt_id' t).const_mul c).fun_neg.const_add q).fun_mul (hasDerivAt_rpow ((-(2 *
        p + 2)) + 1) affine_deriv (by assumption))).fun_mul
      (hasDerivAt_rpow p square_deriv (by assumption))).congr_deriv ?_
    rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < d + e * t))]
    generalize (d + e * t) ^ (-(2 * p + 2)) = X, (a + c * t ^ 2) ^ p = Y
    rw [hQ t]
    generalize eA : d + e * t = A at *
    generalize eN : (-(2 * p + 2)) + 1 = N at *
    generalize eL : -q + c * t = L at *
    generalize eM : q + c * t = M at *
    generalize eO : q + -(c * t) = O at *
    field_simp
    subst e1 e2 eA eN eL eM eO; ring
  have main := hyp2F1_base_symm (p := p) (c := (-(2 * p + 2)) + 2) (z := fun v => 2 * c * q * (d + e
      * v) * ((q + -(c * v))⁻¹ * K₂⁻¹)) hb (by ring)
    (h.mono fun v hv => hv.2.2.2.2.2.2) hBt dB dY (by
      rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < d + e * t))]
      generalize (d + e * t) ^ (-(2 * p + 2)) = X, (a + c * t ^ 2) ^ p = Y
      generalize eA : d + e * t = A at *
      generalize eN : (-(2 * p + 2)) + 1 = N at *
      generalize eL : -q + c * t = L at *
      generalize eM : q + c * t = M at *
      generalize eO : q + -(c * t) = O at *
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

end OSR.Rubi.S1_2_1_2
