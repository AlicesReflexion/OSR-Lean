module

public import OSR.Rubi.C1.S1_1_3_3.Stated3
public import OSR.Toolkit.Hypergeometric2F1Real
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.EllipticRoot

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.3: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x^n)^p (c + d x^n)^q dx` for `n (p + q + 1) + 1 = 0`, over ℝ: `1 - z` is
`c (a + b x^n)/(a (c + d x^n))`. -/

namespace OSR.Rubi.S1_1_3_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 1.1.3.3 #6 for `n > 0` and `(b c - a d)/a > 0`, over ℝ. -/
theorem rule8_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule8_nondegenerate.heads rule8_nondegenerate .real := by
  refine ⟨hyp2F1_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have H := Hyp2F1Calc.real (by simp [rule8_nondegenerate.heads, rule8.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rule8_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_neg_one, Interp.withExt, Interp.real, intValue?_eq, pow_realWith,
    intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "q" =
      q at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, p = k := by assumption
  have hn : 0 < n := by assumption
  have hi : ∀ k : ℤ, n⁻¹ ≠ k := by assumption
  have hb : ¬NonposInt n⁻¹ := not_nonposInt_pos (by positivity)
  have hX : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined v n := by assumption
  obtain rfl : q = -(k : ℝ) - 1 - n⁻¹ := by
    field_simp; linarith
  have hC : ∀ᶠ v in 𝓝 t, 0 < c + d * v ^ n := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExt.realWith E).powDefined (c + d * v ^ n) (-(k : ℝ) - 1 - n⁻¹)).mono fun v h =>
        pos_of_powDefined h (fun j h => hi (-j - k - 1) (by push_cast; linarith))
  have hX0 : ∀ᶠ v in 𝓝 t, 0 ≤ v ^ n := by
    trace_state
    have he : (∃ j : ℤ, n * 2⁻¹ = j) ∨ ∀ x : ℤ, n ≠ x := by assumption
    filter_upwards [hX] with v hv
    rcases he with ⟨j, hj⟩ | he
    · obtain rfl : n = ((2 * j : ℤ) : ℝ) := by push_cast; linarith
      rw [Real.rpow_intCast, zpow_mul]
      exact zpow_nonneg (by positivity) _
    · exact Real.rpow_nonneg (pos_of_powDefined hv he).le _
  obtain ⟨M, dX, hM⟩ := monomial_deriv (Q := fun _ => True) hn (.inr hX.self_of_nhds)
  have ha : a ≠ 0 := by assumption
  have hc : c ≠ 0 := by assumption
  have hκ : 0 < (b * c + -(a * d)) * a⁻¹ := by assumption
  have d1 : (PowerExt.realWith E).powDefined a k := K.int_defined _ _ ha
  have d2 : (PowerExt.realWith E).powDefined c (k + 1) := by
    exact_mod_cast K.int_defined _ (k + 1) hc
  have e1 : c ^ ((k : ℝ) + 1) = c ^ k * c := by rw [Real.rpow_add_one hc, Real.rpow_intCast]
  have d3 : c ^ ((k : ℝ) + 1) ≠ 0 := by rw [e1]; exact mul_ne_zero (zpow_ne_zero _ hc) hc
  have h : ∀ᶠ v in 𝓝 t, 0 < c + d * v ^ n ∧
      0 ≤ c + d * v ^ n ∧
      0 < (c + d * v ^ n) ^ n⁻¹ ∧
      (a * d + -(b * c)) * v ^ n * ((c + d * v ^ n)⁻¹ * a⁻¹) < 1 := by
    filter_upwards [hC, hX0] with v h1 hx
    refine ⟨h1, h1.le, Real.rpow_pos_of_pos h1 _, ?_⟩
    have h3 : 0 ≤ (b * c + -(a * d)) * a⁻¹ * (v ^ n * (c + d * v ^ n)⁻¹) := by positivity
    linarith
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) (n⁻¹) (-(k : ℝ)) (1 + n⁻¹) ((a * d + -(b *
      c)) * v ^ n * ((c + d * v ^ n)⁻¹ * a⁻¹))) := by
    filter_upwards [h] with v hv
    exact (hyp2F1_dom hb (by ring) hv.2.2.2).symm
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hzt := ht.2.2.2
  casesm* _ ∧ _
  have dY : HasDerivAt (fun v => v * ((c + d * v ^ n) ^ n⁻¹)⁻¹) ((n⁻¹) * (n * c * ((c + d * t ^ n) ^
      n⁻¹)⁻¹ * (c + d * t ^ n)⁻¹)) t := by
    refine ((hasDerivAt_id' t).fun_mul ((hasDerivAt_rpow n⁻¹ ((dX.const_mul d).const_add c) (by
        assumption)).fun_inv (ne_of_gt (by assumption)))).congr_deriv ?_
    generalize (c + d * t ^ n) ^ n⁻¹ = Y at *
    generalize eC : c + d * t ^ n = C at *
    field_simp
    rw [← eC]
    linear_combination (-d) * hM
  have dZ : HasDerivAt (fun v => (a * d + -(b * c)) * v ^ n * ((c + d * v ^ n)⁻¹ * a⁻¹)) ((a * d +
      -(b * c)) * a⁻¹ * (c * M / (c + d * t ^ n) ^ 2)) t := by
    refine ((dX.const_mul _).fun_mul ((((dX.const_mul d).const_add c).fun_inv (ne_of_gt (by
        assumption))).mul_const _)).congr_deriv ?_
    field_simp
    ring
  have main := hyp2F1_int_symm (p := (k : ℝ)) (c := 1 + n⁻¹) (t := t)
    (z := fun v => (a * d + -(b * c)) * v ^ n * ((c + d * v ^ n)⁻¹ * a⁻¹)) hb (by ring) hzt dY dZ
        (by
      generalize (c + d * t ^ n) ^ n⁻¹ = Y at *
      generalize eC : c + d * t ^ n = C at *
      field_simp
      linear_combination (a * d - b * c) * hM)
  refine ((main.const_mul (a ^ k * (c ^ k * c)⁻¹)).congr_of_eventuallyEq (h.mono fun v hv =>
      ?_)).congr_deriv ?_
  · dsimp only
    rw [e1, Real.rpow_intCast]
    ring
  · rw [show 1 - (a * d + -(b * c)) * t ^ n * ((c + d * t ^ n)⁻¹ * a⁻¹) =
      c * (a + b * t ^ n) * ((c + d * t ^ n)⁻¹ * a⁻¹) by
        have hC0 := ne_of_gt (by assumption : 0 < c + d * t ^ n)
        generalize t ^ n = X at *
        generalize eC : c + d * X = C at *
        field_simp
        subst eC; ring,
      show (c + d * t ^ n) ^ (-(k : ℝ) - 1 - n⁻¹) =
        ((c + d * t ^ n) ^ k)⁻¹ * (c + d * t ^ n)⁻¹ * ((c + d * t ^ n) ^ n⁻¹)⁻¹ by
        rw [Real.rpow_sub (by assumption), Real.rpow_sub_one (ne_of_gt (by assumption)),
          Real.rpow_neg (le_of_lt (by assumption)), Real.rpow_intCast]
        ring]
    simp only [Real.rpow_intCast, mul_zpow, inv_zpow]
    have z1 := zpow_ne_zero k ha
    have z2 := zpow_ne_zero k hc
    have z3 := zpow_ne_zero k (ne_of_gt (by assumption : 0 < c + d * t ^ n))
    generalize a ^ k = X₁, c ^ k = X₂, (c + d * t ^ n) ^ k = X₃ at *
    field_simp

/-- RUBI 1.1.3.3 #7 for `n > 0` and `c/a > 0`, over ℝ. -/
theorem rule9_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule9_nondegenerate.heads rule9_nondegenerate .real := by
  refine ⟨hyp2F1_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have H := Hyp2F1Calc.real (by simp [rule9_nondegenerate.heads, rule9.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rule9_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_neg_one, Interp.withExt, Interp.real, intValue?_eq, pow_realWith,
    intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "q" =
      q at *
  casesm* _ ∧ _
  have hp : ∀ k : ℤ, p ≠ k := by assumption
  have hq : ∀ k : ℤ, q ≠ k := by assumption
  have hκ : 0 < c * a⁻¹ := by assumption
  have hn : 0 < n := by assumption
  have a0 : a ≠ 0 := by assumption
  have c0 : c ≠ 0 := by assumption
  have hb : ¬NonposInt n⁻¹ := not_nonposInt_pos (by positivity)
  have hX : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined v n := by assumption
  have hA : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ n := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExt.realWith E).powDefined (a + b * v ^ n) p).mono fun v h => pos_of_powDefined h hp
  have hC : ∀ᶠ v in 𝓝 t, 0 < c + d * v ^ n := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExt.realWith E).powDefined (c + d * v ^ n) q).mono fun v h => pos_of_powDefined h hq
  obtain rfl : q = -(n⁻¹ + p) - 1 := by
    field_simp; linarith
  obtain ⟨M, dX, hM⟩ := monomial_deriv (Q := fun _ => True) hn (.inr hX.self_of_nhds)
  have h : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ n ∧
      0 < c + d * v ^ n ∧
      0 < c * (a + b * v ^ n) * ((c + d * v ^ n)⁻¹ * a⁻¹) ∧
      (a * d + -(b * c)) * v ^ n * ((c + d * v ^ n)⁻¹ * a⁻¹) = 1 - c * (a + b * v ^ n) * ((c + d * v
          ^ n)⁻¹ * a⁻¹) := by
    filter_upwards [hA, hC] with v h1 h2
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [show c * (a + b * v ^ n) * ((c + d * v ^ n)⁻¹ * a⁻¹) =
        c * a⁻¹ * ((a + b * v ^ n) * (c + d * v ^ n)⁻¹) by ring]
      positivity
    · field_simp
      ring
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) (n⁻¹) (-p) (1 + n⁻¹) ((a * d + -(b * c)) *
      v ^ n * ((c + d * v ^ n)⁻¹ * a⁻¹))) := by
    filter_upwards [h] with v hv
    have hv1 := hv.2.2.1
    have hv2 := hv.2.2.2
    exact (hyp2F1_dom hb (by ring) (by rw [hv2]; linarith)).symm
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hBt := ht.2.2.1
  have hzt := ht.2.2.2
  casesm* _ ∧ _
  have dB : HasDerivAt (fun v => c * (a + b * v ^ n) * ((c + d * v ^ n)⁻¹ * a⁻¹)) (c * a⁻¹ * (M * (b
      * c + -(a * d)) / (c + d * t ^ n) ^ 2)) t := by
    refine (((dX.const_mul b).const_add a |>.const_mul _).fun_mul ((((dX.const_mul d).const_add
        c).fun_inv (ne_of_gt (by assumption))).mul_const _)).congr_deriv ?_
    field_simp
    ring
  have dY : HasDerivAt (fun v => v * (a + b * v ^ n) ^ p * ((c + d * v ^ n) ^ (n⁻¹ + p))⁻¹) ((n⁻¹) *
      (n * c * ((a + b * t ^ n) ^ p * ((c + d * t ^ n) ^ (n⁻¹ + p))⁻¹) * (c + d * t ^ n)⁻¹) + p *
      ((c * a⁻¹ * (M * (b * c + -(a * d)) / (c + d * t ^ n) ^ 2)) / (c * (a + b * t ^ n) * ((c + d *
      t ^ n)⁻¹ * a⁻¹))) * (t * (a + b * t ^ n) ^ p * ((c + d * t ^ n) ^ (n⁻¹ + p))⁻¹)) t := by
    refine (((hasDerivAt_id' t).fun_mul (hasDerivAt_rpow p ((dX.const_mul b).const_add a) (by
        assumption))).fun_mul
      ((hasDerivAt_rpow (n⁻¹ + p) ((dX.const_mul d).const_add c) (by assumption)).fun_inv (ne_of_gt
          (Real.rpow_pos_of_pos (by assumption) _)))).congr_deriv ?_
    have hY := Real.rpow_pos_of_pos (by assumption : 0 < c + d * t ^ n) (n⁻¹ + p)
    generalize (a + b * t ^ n) ^ p = Z, (c + d * t ^ n) ^ (n⁻¹ + p) = Y at *
    generalize t ^ n = X at *
    generalize eA : a + b * X = A at *
    generalize eC : c + d * X = C at *
    rcases eq_or_ne t 0 with rfl | t0
    · obtain rfl : X = 0 := by
        rw [zero_mul] at hM; exact (mul_eq_zero.1 hM.symm).resolve_left hn.ne'
      field_simp
      subst eA eC; ring
    · obtain rfl : M = n * X / t := by field_simp; linarith
      field_simp
      subst eA eC; ring
  have main := hyp2F1_base_symm (p := p) (c := 1 + n⁻¹) (z := fun v => (a * d + -(b * c)) * v ^ n *
      ((c + d * v ^ n)⁻¹ * a⁻¹)) hb (by ring)
    (h.mono fun v hv => hv.2.2.2) hBt dB dY (by
      generalize (a + b * t ^ n) ^ p = Z, (c + d * t ^ n) ^ (n⁻¹ + p) = Y at *
      generalize t ^ n = X at *
      generalize eA : a + b * X = A at *
      generalize eC : c + d * X = C at *
      rcases eq_or_ne t 0 with rfl | t0
      · obtain rfl : X = 0 := by
          rw [zero_mul] at hM; exact (mul_eq_zero.1 hM.symm).resolve_left hn.ne'
        field_simp
        subst eA eC; ring
      · obtain rfl : M = n * X / t := by field_simp; linarith
        field_simp
        subst eA eC; ring)
  refine ((main.const_mul (c⁻¹)).congr_of_eventuallyEq (h.mono fun v hv => ?_)).congr_deriv ?_
  · have hv1 := hv.2.2.1
    dsimp only
    ring
  · rw [rpow_inv_mul (by assumption : 0 < c + d * t ^ n) rfl]
    field_simp

end

end OSR.Rubi.S1_1_3_3
