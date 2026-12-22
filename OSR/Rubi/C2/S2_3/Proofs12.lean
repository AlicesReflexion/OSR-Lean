module

public import OSR.Rubi.C2.S2_3.Stated6
public import OSR.Toolkit.EllipticReal
public import OSR.Toolkit.Hypergeometric2F1Real
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md)

Products of exponentials with a power of `a + b F^(e (c + d x))`, over ℝ: `z = -(b/a) F^(e (c + d
x))`. -/

namespace OSR.Rubi.S2_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 2.3 #56 for `b/a > 0` and a positive second parameter, over ℝ. -/
theorem rule67_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule67_nondegenerate.heads rule67_nondegenerate .real := by
  refine ⟨hyp2F1_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have H := Hyp2F1Calc.real (by simp [rule67_nondegenerate.heads, rule67.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rule67_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_neg_one, Interp.withExt, Interp.real, intValue?_eq, pow_realWith,
    intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = η, env "r" = r, env "s" = s, env "t" = θ, env "p" = p, env "F" = F, env "G" = G,
      env "H" = H at *
  casesm* _ ∧ _
  have hG : 0 < G := by assumption
  have hH : 0 < H := by assumption
  have hF : 0 < F := by assumption
  have lF : Real.log F ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hF (by assumption)
  have a0 : a ≠ 0 := by assumption
  have d0 : d ≠ 0 := by assumption
  have e0 : e ≠ 0 := by assumption
  have hκ : 0 < (g * η * Real.log G + s * θ * Real.log H) * ((Real.log F)⁻¹ * (e⁻¹ * d⁻¹)) := by
    assumption
  have hb := not_nonposInt_pos hκ
  have hS : g * η * Real.log G + s * θ * Real.log H ≠ 0 := fun h => by
    rw [h, zero_mul] at hκ; exact lt_irrefl _ hκ
  have dF : HasDerivAt (fun v => F ^ (e * (c + d * v))) (Real.log F * (e * d) * F ^ (e * (c + d *
      t))) t :=
    (affine_deriv.const_mul e).const_rpow hF
  have dG : HasDerivAt (fun v => G ^ (η * (f + g * v))) (Real.log G * (η * g) * G ^ (η * (f + g *
      t))) t :=
    (affine_deriv.const_mul η).const_rpow hG
  have dH : HasDerivAt (fun v => H ^ (θ * (r + s * v))) (Real.log H * (θ * s) * H ^ (θ * (r + s *
      t))) t :=
    (affine_deriv.const_mul θ).const_rpow hH
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, p = k := by assumption
  have hba : 0 < b * a⁻¹ := by assumption
  have d1 : (PowerExt.realWith E).powDefined a k := K.int_defined _ _ a0
  have h : ∀ᶠ v in 𝓝 t, 0 < F ^ (e * (c + d * v)) ∧
      -(b * a⁻¹ * F ^ (e * (c + d * v))) < 1 := by
    filter_upwards [(.of_forall fun v => Real.rpow_pos_of_pos hF _ : ∀ᶠ v in 𝓝 t, 0 < F ^ (e * (c +
        d * v)))] with v h1
    exact ⟨h1, by linarith [mul_pos hba h1]⟩
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) (-(k : ℝ)) ((g * η * Real.log G + s * θ *
      Real.log H) * ((Real.log F)⁻¹ * (e⁻¹ * d⁻¹))) ((g * η * Real.log G + s * θ * Real.log H) *
      ((Real.log F)⁻¹ * (e⁻¹ * d⁻¹)) + 1) (-(b * a⁻¹ * F ^ (e * (c + d * v))))) := by
    filter_upwards [h] with v hv
    exact hyp2F1_dom hb (by ring) hv.2
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hzt := ht.2
  casesm* _ ∧ _
  have dY : HasDerivAt (fun v => G ^ (η * (f + g * v)) * H ^ (θ * (r + s * v))) (((g * η * Real.log
      G + s * θ * Real.log H) * ((Real.log F)⁻¹ * (e⁻¹ * d⁻¹))) * (e * d * Real.log F * (G ^ (η * (f
      + g * t)) * H ^ (θ * (r + s * t))))) t := by
    refine (dG.fun_mul dH).congr_deriv ?_
    field_simp
  have dZ : HasDerivAt (fun v => -(b * a⁻¹ * F ^ (e * (c + d * v)))) (-(b * a⁻¹ * (Real.log F * (e *
      d) * F ^ (e * (c + d * t))))) t := by
    exact (dF.const_mul _).fun_neg
  have main := hyp2F1_int (p := (k : ℝ)) (c := (g * η * Real.log G + s * θ * Real.log H) *
      ((Real.log F)⁻¹ * (e⁻¹ * d⁻¹)) + 1) (t := t)
    (z := fun v => -(b * a⁻¹ * F ^ (e * (c + d * v)))) hb (by ring) hzt dY dZ (by
      ring)
  refine ((main.const_mul (a ^ k * (g * η * Real.log G + s * θ * Real.log
      H)⁻¹)).congr_of_eventuallyEq (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    rw [Real.rpow_intCast]
    ring
  · rw [show 1 - -(b * a⁻¹ * F ^ (e * (c + d * t))) = (a + b * F ^ (e * (c + d * t))) * a⁻¹ by
      field_simp; ring]
    simp only [Real.rpow_intCast, mul_zpow, inv_zpow]
    have z1 := zpow_ne_zero k a0
    field_simp

/-- RUBI 2.3 #57 for `a > 0` and a positive second parameter, over ℝ. -/
theorem rule68_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule68_nondegenerate.heads rule68_nondegenerate .real := by
  refine ⟨hyp2F1_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have H := Hyp2F1Calc.real (by simp [rule68_nondegenerate.heads, rule68.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rule68_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_neg_one, Interp.withExt, Interp.real, intValue?_eq, pow_realWith,
    intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = η, env "r" = r, env "s" = s, env "t" = θ, env "p" = p, env "F" = F, env "G" = G,
      env "H" = H at *
  casesm* _ ∧ _
  have hG : 0 < G := by assumption
  have hH : 0 < H := by assumption
  have hF : 0 < F := by assumption
  have lF : Real.log F ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hF (by assumption)
  have a0 : a ≠ 0 := by assumption
  have d0 : d ≠ 0 := by assumption
  have e0 : e ≠ 0 := by assumption
  have hκ : 0 < (g * η * Real.log G + s * θ * Real.log H) * ((Real.log F)⁻¹ * (e⁻¹ * d⁻¹)) := by
    assumption
  have hb := not_nonposInt_pos hκ
  have hS : g * η * Real.log G + s * θ * Real.log H ≠ 0 := fun h => by
    rw [h, zero_mul] at hκ; exact lt_irrefl _ hκ
  have dF : HasDerivAt (fun v => F ^ (e * (c + d * v))) (Real.log F * (e * d) * F ^ (e * (c + d *
      t))) t :=
    (affine_deriv.const_mul e).const_rpow hF
  have dG : HasDerivAt (fun v => G ^ (η * (f + g * v))) (Real.log G * (η * g) * G ^ (η * (f + g *
      t))) t :=
    (affine_deriv.const_mul η).const_rpow hG
  have dH : HasDerivAt (fun v => H ^ (θ * (r + s * v))) (Real.log H * (θ * s) * H ^ (θ * (r + s *
      t))) t :=
    (affine_deriv.const_mul θ).const_rpow hH
  have hp : ∀ k : ℤ, p ≠ k := by assumption
  have ha : 0 < a := by assumption
  have hA : ∀ᶠ v in 𝓝 t, 0 < a + b * F ^ (e * (c + d * v)) := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExt.realWith E).powDefined (a + b * F ^ (e * (c + d * v))) p).mono fun v h =>
        pos_of_powDefined h hp
  have h : ∀ᶠ v in 𝓝 t, 0 < a + b * F ^ (e * (c + d * v)) ∧
      0 < (a + b * F ^ (e * (c + d * v))) * a⁻¹ ∧
      -(b * a⁻¹ * F ^ (e * (c + d * v))) = 1 - (a + b * F ^ (e * (c + d * v))) * a⁻¹ := by
    filter_upwards [hA] with v h1
    refine ⟨h1, by positivity, ?_⟩
    field_simp
    ring
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) (-p) ((g * η * Real.log G + s * θ *
      Real.log H) * ((Real.log F)⁻¹ * (e⁻¹ * d⁻¹))) ((g * η * Real.log G + s * θ * Real.log H) *
      ((Real.log F)⁻¹ * (e⁻¹ * d⁻¹)) + 1) (-(b * a⁻¹ * F ^ (e * (c + d * v))))) := by
    filter_upwards [h] with v hv
    have hv1 := hv.2.1
    have hv2 := hv.2.2
    exact hyp2F1_dom hb (by ring) (by rw [hv2]; linarith)
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hBt := ht.2.1
  have hzt := ht.2.2
  casesm* _ ∧ _
  have dB : HasDerivAt (fun v => (a + b * F ^ (e * (c + d * v))) * a⁻¹) (b * (Real.log F * (e * d) *
      F ^ (e * (c + d * t))) * a⁻¹) t := by
    exact ((dF.const_mul b).const_add a).mul_const _
  have dY : HasDerivAt (fun v => G ^ (η * (f + g * v)) * H ^ (θ * (r + s * v)) * (a + b * F ^ (e *
      (c + d * v))) ^ p) (((g * η * Real.log G + s * θ * Real.log H) * ((Real.log F)⁻¹ * (e⁻¹ *
      d⁻¹))) * (e * d * Real.log F * (G ^ (η * (f + g * t)) * H ^ (θ * (r + s * t)) * (a + b * F ^
      (e * (c + d * t))) ^ p)) + p * ((b * (Real.log F * (e * d) * F ^ (e * (c + d * t))) * a⁻¹) /
      ((a + b * F ^ (e * (c + d * t))) * a⁻¹)) * (G ^ (η * (f + g * t)) * H ^ (θ * (r + s * t)) * (a
      + b * F ^ (e * (c + d * t))) ^ p)) t := by
    refine ((dG.fun_mul dH).fun_mul (hasDerivAt_rpow p ((dF.const_mul b).const_add a) (by
        assumption))).congr_deriv ?_
    generalize F ^ (e * (c + d * t)) = W at *
    generalize G ^ (η * (f + g * t)) = X, H ^ (θ * (r + s * t)) = Y at *
    generalize (a + b * W) ^ p = Z
    generalize Real.log F = l at *
    generalize Real.log G = l₁ at *
    generalize Real.log H = l₂ at *
    generalize eA : a + b * W = A at *
    field_simp
  have main := hyp2F1_base (p := p) (c := (g * η * Real.log G + s * θ * Real.log H) * ((Real.log
      F)⁻¹ * (e⁻¹ * d⁻¹)) + 1) (z := fun v => -(b * a⁻¹ * F ^ (e * (c + d * v)))) hb (by ring)
    (h.mono fun v hv => hv.2.2) hBt dB dY (by
      generalize F ^ (e * (c + d * t)) = W at *
      generalize G ^ (η * (f + g * t)) = X, H ^ (θ * (r + s * t)) = Y at *
      generalize (a + b * W) ^ p = Z
      generalize Real.log F = l at *
      generalize Real.log G = l₁ at *
      generalize Real.log H = l₂ at *
      generalize eA : a + b * W = A at *
      field_simp
      subst eA; ring)
  refine ((main.const_mul ((g * η * Real.log G + s * θ * Real.log H)⁻¹)).congr_of_eventuallyEq
      (h.mono fun v hv => ?_)).congr_deriv ?_
  · have hv1 := hv.2.1
    dsimp only
    ring
  · field_simp

end

end OSR.Rubi.S2_3
