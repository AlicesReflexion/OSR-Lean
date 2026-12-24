module

public import OSR.Rubi.C3.S3_5.Stated
public import OSR.Rubi.C3.S3_5.Stated6
public import OSR.Toolkit.BranchCutDirect
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.ExponentialRules
public import OSR.Toolkit.LogarithmParts
public import OSR.Toolkit.LogarithmRatios
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section
namespace OSR.Rubi.S3_5
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `S (ln (d + e Y) - ln (1 + e/d Y))/C + Φ`: the difference of the logarithms is locally constant. -/
theorem deriv_ln_scaled {𝕜 : Type} [NontriviallyNormedField 𝕜] {l₁ l₂ S Y Φ : 𝕜 → 𝕜} {C d e s y t : 𝕜} (hd : d ≠ 0)
    (hC : C ≠ 0) (h0 : d + e * Y t ≠ 0) (h₁ : HasDerivAt l₁ (d + e * Y t)⁻¹ (d + e * Y t))
    (h₂ : HasDerivAt l₂ (1 + e * d⁻¹ * Y t)⁻¹ (1 + e * d⁻¹ * Y t)) (hY : HasDerivAt Y y t)
    (hS : HasDerivAt S (C * s) t) (hΦ : HasDerivAt Φ (s * l₂ (1 + e * d⁻¹ * Y t)) t) :
    HasDerivAt (fun v => S v * l₁ (d + e * Y v) * C⁻¹ + -(S v * l₂ (1 + e * d⁻¹ * Y v) * C⁻¹) + Φ v)
      (s * l₁ (d + e * Y t)) t := by
  have h3 : HasDerivAt (fun v => l₁ (d + e * Y v)) _ t :=
    chain (f := fun v => d + e * Y v) h₁ ((hY.const_mul e).const_add d)
  have h4 : HasDerivAt (fun v => l₂ (1 + e * d⁻¹ * Y v)) _ t :=
    chain (f := fun v => 1 + e * d⁻¹ * Y v) h₂ ((hY.const_mul (e * d⁻¹)).const_add 1)
  refine ((((hS.fun_mul h3).mul_const C⁻¹).fun_add ((hS.fun_mul h4).mul_const C⁻¹).fun_neg).fun_add hΦ).congr_deriv ?_
  have h5 : 1 + e * d⁻¹ * Y t = (d + e * Y t) * d⁻¹ := by field_simp
  rw [h5]
  field_simp
  ring

/-- The derivative of `(f + g x) ^ (m + 1)`. -/
theorem deriv_linear_succ {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {f g m t : 𝕜} (h : P.powDefined (f + g * t) m) :
    HasDerivAt (fun v => P.pow (f + g * v) (m + 1)) (g * (m + 1) * P.pow (f + g * t) m) t := by
  have h0 := K.ne_zero _ _ h
  have h1 : P.pow (f + g * t) (m + 1) = P.pow (f + g * t) m * (f + g * t) := by
    simpa using K.pow_add_int _ m 1 h0
  refine (K.hasDerivAt_affine (by simpa using K.shift_defined _ _ 1 h)).congr_deriv ?_
  rw [h1]
  field_simp

/-- RUBI 3.5 #8, with `ln |·|` over ℝ. -/
theorem rule15_real_form_v2fractional_real : rule15_real_form.HoldsFX rule15_real_form.heads .real :=
  ⟨by simp [Supported, rule15_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    have B := ExpBase.real E
    have C := FunCalc.realWith E
    simp [rule15_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "F" = F at *
    obtain ⟨m1, g0, d0⟩ := hcs
    have m0 : m + 1 ≠ 0 := fun h => m1 (eq_neg_of_add_eq_zero_left h)
    have w := hF.self_of_nhds
    have hq : HasDerivAt (fun v => c * (a + b * v)) _ t := (((hasDerivAt_id' t).const_mul b).const_add a).const_mul c
    have hY := deriv_pow_comp K (B.deriv_pow C hq (hF.mono fun v w => w.2.1.1)) w.2.1.2
    have shift : ∀ v, (PowerExt.realWith E).powDefined (f + g * v) m → (PowerExt.realWith E).powDefined (f + g * v) (m + 1) := fun v h => by
      simpa using K.shift_defined _ _ 1 h
    have w0 := L.ln_ne _ w.2.2
    have h2 : ∀ y : ℝ, d + e * y ≠ 0 → 1 + e * d⁻¹ * y ≠ 0 := fun y h h1 => h (by
      have : d + e * y = d * (1 + e * d⁻¹ * y) := by field_simp
      rw [this, h1, mul_zero])
    refine ⟨hF.mono fun v w => ⟨w.1, ⟨.inl d0, w.2.1⟩, h2 _ (L.ln_ne _ w.2.2)⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => ⟨⟨⟨shift v w.1, w.2⟩, .inl ⟨g0, m0⟩⟩, ⟨shift v w.1, ⟨.inl d0, w.2.1⟩, h2 _ (L.ln_ne _ w.2.2)⟩, .inl ⟨g0, m0⟩⟩, ?_⟩⟩
    exact deriv_ln_scaled d0 (mul_ne_zero g0 m0) w0 (L.ln _ w.2.2) (Real.hasDerivAt_log (h2 _ w0)) hY
      (deriv_linear_succ K w.1) hΦ⟩

/-- RUBI 3.5 #8, off the branch cuts. -/
theorem rule15_v2fractional_complex : rule15.HoldsFX rule15.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule15.heads])
    (fun E _ => cutThin_add (by decide) fun env hcs t hF => by
      obtain ⟨-, hv⟩ := moves_sound hcs
        (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))))
        (by decide) (hF.mono fun v h => (definedF_within rule15.body (by decide)).1 h)
      simp [rule15, CondF, DefinedF, evalF, -eventually_and] at hcs hF hv ⊢
      refine ⟨hF.mono fun v w => ⟨.inl hcs.2.2.1, w.2.1⟩, (hv.const_mul (inv_ne_zero hcs.2.2.1)).congr fun v => ?_⟩
      have := hcs.2.2.1
      simp [PowerExt.complexWith, Complex.cpow_neg_one]
      field_simp) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := Toolkit.LogCalc.offLog E
    have B := ExpBase.offLog E
    have C := FunCalc.offLog E
    simp [rule15, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "F" = F at *
    obtain ⟨m1, g0, d0, -⟩ := hcs
    have m0 : m + 1 ≠ 0 := fun h => m1 (eq_neg_of_add_eq_zero_left h)
    have w := hF.self_of_nhds
    have hq : HasDerivAt (fun v => c * (a + b * v)) _ t := (((hasDerivAt_id' t).const_mul b).const_add a).const_mul c
    have hY := deriv_pow_comp K (B.deriv_pow C hq (hF.mono fun v w => w.2.1.1)) w.2.1.2
    have shift : ∀ v, (offLogPower E).powDefined (f + g * v) m → (offLogPower E).powDefined (f + g * v) (m + 1) := fun v h => by
      simpa using K.shift_defined _ _ 1 h
    have w0 := L.ln_ne _ w.2.2
    have z := hD.self_of_nhds
    refine ⟨by filter_upwards [hF, hD] with v w z; exact ⟨w.1, ⟨.inl d0, w.2.1⟩, z.1⟩, fun Φ hΦ =>
      ⟨by filter_upwards [hF, hD] with v w z; exact ⟨⟨⟨shift v w.1, w.2⟩, .inl ⟨g0, m0⟩⟩, ⟨shift v w.1, ⟨.inl d0, w.2.1⟩, z.1⟩, .inl ⟨g0, m0⟩⟩, ?_⟩⟩
    exact deriv_ln_scaled d0 (mul_ne_zero g0 m0) w0 (L.ln _ w.2.2) (L.ln _ z.1) hY (deriv_linear_succ K w.1) hΦ

end OSR.Rubi.S3_5
