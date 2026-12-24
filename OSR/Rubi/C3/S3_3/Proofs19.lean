module

public import OSR.Rubi.C3.S3_3.Stated
public import OSR.Rubi.C3.S3_3.Stated5
public import OSR.Rubi.C3.S3_3.Stated7
public import OSR.Toolkit.BranchCutDirect
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.LogarithmLinear
public import OSR.Toolkit.LogarithmRatios
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: integration by parts and locally constant differences -/

namespace OSR.Rubi.S3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.3 #4, off the branch cuts. -/
theorem rule4_v2fractional_complex : rule4.HoldsFX rule4.heads .complex :=
  holdsFX_offCut_rec ⟨rfl, rfl, by simp [rule4]⟩ (by simp [Supported, rule4.heads])
    (fun E _ => cutThin_of_moves (by decide)) fun E _ env hcs t hF => by
    have K := PowerCalc.complexWith E
    have K' := (Laws.offLog E).pow
    have L := LogCalc.offLog E
    have nz : ∀ z : ℂ, z ∈ Complex.slitPlane → (Interp.complex.withExt E).lnDefined z :=
      fun _ => Complex.slitPlane_ne_zero
    simp [rule4, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
    have h := hF.self_of_nhds
    have hcd : c * d ≠ 0 := by
      rintro h0
      rw [h0] at hcs
      exact absurd hcs.2.2 (lt_irrefl _)
    have hd := right_ne_zero_of_mul hcd
    have h2 : ∀ v : ℂ, c * (d + e * v) = c * d * (1 + e * v * d⁻¹) := fun v => by field_simp
    have h3 : ∀ v : ℂ, (Interp.complex.withExt E).lnDefined (c * (d + e * v)) → 1 + e * v * d⁻¹ ≠ 0 := fun v hv => by
      have hv : c * (d + e * v) ≠ 0 := hv
      rw [h2] at hv; exact right_ne_zero_of_mul hv
    refine ⟨hF.mono fun v w => ⟨⟨.inl hd, h3 v w.1.1⟩, w.1.2⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => ⟨hcd, nz _ w.2⟩, ?_⟩⟩
    refine (((L.ln _ h.2).const_mul (a + b * (Interp.complex.withExt E).ln (c * d))).fun_add
      (hΦ.const_mul b)).congr_deriv ?_
    rw [h2, ln_pos_mul_complex E _ _ hcs (h3 _ h.1.1)]
    ring

/-- RUBI 3.3 #4, with `ln |·|` over ℝ. -/
theorem rule4_real_form_v2fractional_real : rule4_real_form.HoldsFX rule4_real_form.heads .real :=
  ⟨by simp [Supported, rule4_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule4_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
    have h := hF.self_of_nhds
    have h2 : ∀ v : ℝ, c * (d + e * v) = c * d * (1 + e * v * d⁻¹) := fun v => by field_simp
    have h3 : ∀ v : ℝ, c * (d + e * v) ≠ 0 → c * d ≠ 0 ∧ 1 + e * v * d⁻¹ ≠ 0 := fun v hv => by
      rw [h2] at hv; exact mul_ne_zero_iff.1 hv
    refine ⟨hF.mono fun v w => ⟨⟨.inl hcs, (h3 v (L.ln_ne _ w.1)).2⟩, w.2⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => ⟨(h3 v (L.ln_ne _ w.1)).1, ne_zero_of_or K w.2⟩, ?_⟩⟩
    refine (((Real.hasDerivAt_log (ne_zero_of_or K h.2)).const_mul (a + b * Real.log (c * d))).fun_add
      (hΦ.const_mul b)).congr_deriv ?_
    have h4 : (Interp.real.withExt E).ln (c * (d + e * t)) = Real.log (c * d) + Real.log (1 + e * t * d⁻¹) := by
      have h5 := h3 t (L.ln_ne _ h.1)
      rw [h2]
      exact Real.log_mul h5.1 h5.2
    rw [h4]
    ring⟩

/-- RUBI 3.3 #6, off the branch cuts. -/
theorem rule6_logLinearOverLinear_v2fractional_complex : rule6_logLinearOverLinear.HoldsFX rule6_logLinearOverLinear.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule6_logLinearOverLinear.heads])
    (fun E _ => cutThin_add (by decide) fun env hcs t hF => by
      simp [rule6_logLinearOverLinear, CondF, DefinedF, evalF, -eventually_and] at hcs hF
      have hk : env "e" * env "f" + -(env "d" * env "g") ≠ 0 := hcs.1
      simp [rule6_logLinearOverLinear, evalF, DefinedF, (PowerCalc.complexWith E).pow_neg_one, -mul_inv_rev]
      exact ⟨.inl hk, varies_scaled hcs.2.1 hcs.2.2.2 hk⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := LogCalc.offLog E
    simp [rule6_logLinearOverLinear, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    replace hF := hF.and hD
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
    have h := hF.self_of_nhds
    have hy : e * (f + g * t) * (e * f + -(d * g))⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K h.1.2)) (inv_ne_zero hcs.1)
    have hS := deriv_add_ln_linear K L a b h.1.1.1 h.1.1.2
    refine ⟨hF.mono fun v w => ⟨⟨.inl hcs.1, w.2.1⟩, .inl (K.ne_zero _ _ w.1.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, w.2.1⟩, w.1.1⟩, .inl hcs.2.2.2⟩, ?_⟩⟩
    exact deriv_ln_over_parts (C := b * e * n) (w := (d + e * t)⁻¹) hcs.2.2.2 hy (L.ln _ h.2.1)
      (logDeriv_scaled (ne_zero_of_or K h.1.2)) (hS.congr_deriv (by ring)) hΦ

/-- RUBI 3.3 #6, with `ln |·|` over ℝ. -/
theorem rule6_logLinearOverLinear_real_form_v2fractional_real : rule6_logLinearOverLinear_real_form.HoldsFX rule6_logLinearOverLinear_real_form.heads .real :=
  ⟨by simp [Supported, rule6_logLinearOverLinear_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule6_logLinearOverLinear_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
    have h := hF.self_of_nhds
    have hy : e * (f + g * t) * (e * f + -(d * g))⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K h.2)) (inv_ne_zero hcs.1)
    have hS := deriv_add_ln_linear K L a b h.1.1 h.1.2
    refine ⟨hF.mono fun v w => ⟨⟨.inl hcs.1, mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K w.2)) (inv_ne_zero hcs.1)⟩, .inl (K.ne_zero _ _ w.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K w.2)) (inv_ne_zero hcs.1)⟩, w.1⟩, .inl hcs.2.2⟩, ?_⟩⟩
    exact deriv_ln_over_parts (C := b * e * n) (w := (d + e * t)⁻¹) hcs.2.2 hy (Real.hasDerivAt_log hy)
      (logDeriv_scaled (ne_zero_of_or K h.2)) (hS.congr_deriv (by ring)) hΦ⟩

/-- Rubi 4.17.3.0, 3.3 #6, off the branch cuts. -/
theorem rule6_v2fractional_complex : rule6.HoldsFX rule6.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule6.heads])
    (fun E _ => cutThin_add (by decide) fun env hcs t hF => by
      simp [rule6, CondF, DefinedF, evalF, -eventually_and] at hcs hF
      have hk : env "e" * env "f" + -(env "d" * env "g") ≠ 0 := hcs.1
      simp [rule6, evalF, DefinedF, (PowerCalc.complexWith E).pow_neg_one, -mul_inv_rev]
      exact ⟨.inl hk, varies_scaled hcs.2.1 hcs.2.2.2 hk⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := LogCalc.offLog E
    simp [rule6, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    replace hF := hF.and hD
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
    have h := hF.self_of_nhds
    have hy : e * (f + g * t) * (e * f + -(d * g))⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K h.1.2)) (inv_ne_zero hcs.1)
    have hS := deriv_add_ln_linear K L a b h.1.1.1 h.1.1.2
    refine ⟨hF.mono fun v w => ⟨⟨.inl hcs.1, w.2.1⟩, .inl (K.ne_zero _ _ w.1.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, w.2.1⟩, w.1.1⟩, .inl hcs.2.2.2⟩, ?_⟩⟩
    exact deriv_ln_over_parts (C := b * e * n) (w := (d + e * t)⁻¹) hcs.2.2.2 hy (L.ln _ h.2.1)
      (logDeriv_scaled (ne_zero_of_or K h.1.2)) (hS.congr_deriv (by ring)) hΦ

/-- Rubi 4.17.3.0, 3.3 #6, with `ln |·|` over ℝ. -/
theorem rule6_real_form_v2fractional_real : rule6_real_form.HoldsFX rule6_real_form.heads .real :=
  ⟨by simp [Supported, rule6_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule6_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
    have h := hF.self_of_nhds
    have hy : e * (f + g * t) * (e * f + -(d * g))⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K h.2)) (inv_ne_zero hcs.1)
    have hS := deriv_add_ln_linear K L a b h.1.1 h.1.2
    refine ⟨hF.mono fun v w => ⟨⟨.inl hcs.1, mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K w.2)) (inv_ne_zero hcs.1)⟩, .inl (K.ne_zero _ _ w.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K w.2)) (inv_ne_zero hcs.1)⟩, w.1⟩, .inl hcs.2.2⟩, ?_⟩⟩
    exact deriv_ln_over_parts (C := b * e * n) (w := (d + e * t)⁻¹) hcs.2.2 hy (Real.hasDerivAt_log hy)
      (logDeriv_scaled (ne_zero_of_or K h.2)) (hS.congr_deriv (by ring)) hΦ⟩

/-- RUBI 3.3 #8, off the branch cuts. -/
theorem rule8_logLinearPowerOverLinear_v2fractional_complex : rule8_logLinearPowerOverLinear.HoldsFX rule8_logLinearPowerOverLinear.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule8_logLinearPowerOverLinear.heads])
    (fun E _ => cutThin_add (by decide) fun env hcs t hF => by
      simp [rule8_logLinearPowerOverLinear, CondF, DefinedF, evalF, -eventually_and] at hcs hF
      have hk : env "e" * env "f" + -(env "d" * env "g") ≠ 0 := hcs.1
      simp [rule8_logLinearPowerOverLinear, evalF, DefinedF, (PowerCalc.complexWith E).pow_neg_one, -mul_inv_rev]
      exact ⟨.inl hk, varies_scaled hcs.2.1 hcs.2.2.2 hk⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := LogCalc.offLog E
    simp [rule8_logLinearPowerOverLinear, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    replace hF := hF.and hD
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n, env "p" = p at *
    have h := hF.self_of_nhds
    have shift : ∀ v, (offLogPower E).powDefined v p → (offLogPower E).powDefined v (p + -1) := fun v hv => by
      simpa using K.shift_defined _ _ (-1) hv
    have hy : e * (f + g * t) * (e * f + -(d * g))⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K h.1.2)) (inv_ne_zero hcs.1)
    have hS := deriv_add_ln_linear K L a b h.1.1.1.1 h.1.1.1.2
    refine ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, w.2.1⟩, w.1.1.1, shift _ w.1.1.2⟩, .inl (K.ne_zero _ _ w.1.1.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, w.2.1⟩, w.1.1⟩, .inl hcs.2.2.2⟩, ?_⟩⟩
    have hS' := deriv_pow_comp K hS h.1.1.2
    have hU := K.ne_zero _ _ h.1.1.2
    exact deriv_ln_over_parts (C := b * e * n * p) hcs.2.2.2 hy (L.ln _ h.2.1)
      (logDeriv_scaled (ne_zero_of_or K h.1.2)) (hS'.congr_deriv (by
        rw [← sub_eq_add_neg, K.pow_sub_one _ hU]
        ring)) (hΦ.congr_deriv (mul_assoc _ _ _))

/-- RUBI 3.3 #8, with `ln |·|` over ℝ. -/
theorem rule8_logLinearPowerOverLinear_real_form_v2fractional_real : rule8_logLinearPowerOverLinear_real_form.HoldsFX rule8_logLinearPowerOverLinear_real_form.heads .real :=
  ⟨by simp [Supported, rule8_logLinearPowerOverLinear_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule8_logLinearPowerOverLinear_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n, env "p" = p at *
    have h := hF.self_of_nhds
    have shift : ∀ v, (PowerExt.realWith E).powDefined v p → (PowerExt.realWith E).powDefined v (p + -1) := fun v hv => by
      simpa using K.shift_defined _ _ (-1) hv
    have hy : e * (f + g * t) * (e * f + -(d * g))⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K h.2)) (inv_ne_zero hcs.1)
    have hS := deriv_add_ln_linear K L a b h.1.1.1 h.1.1.2
    refine ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K w.2)) (inv_ne_zero hcs.1)⟩, w.1.1, shift _ w.1.2⟩, .inl (K.ne_zero _ _ w.1.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K w.2)) (inv_ne_zero hcs.1)⟩, w.1⟩, .inl hcs.2.2⟩, ?_⟩⟩
    have hS' := deriv_pow_comp K hS h.1.2
    have hU := K.ne_zero _ _ h.1.2
    exact deriv_ln_over_parts (C := b * e * n * p) hcs.2.2 hy (Real.hasDerivAt_log hy)
      (logDeriv_scaled (ne_zero_of_or K h.2)) (hS'.congr_deriv (by
        rw [← sub_eq_add_neg, K.pow_sub_one _ hU]
        ring)) (hΦ.congr_deriv (mul_assoc _ _ _))⟩

/-- Rubi 4.17.3.0, 3.3 #8, off the branch cuts. -/
theorem rule8_v2fractional_complex : rule8.HoldsFX rule8.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule8.heads])
    (fun E _ => cutThin_add (by decide) fun env hcs t hF => by
      simp [rule8, CondF, DefinedF, evalF, -eventually_and] at hcs hF
      have hk : env "e" * env "f" + -(env "d" * env "g") ≠ 0 := hcs.1
      simp [rule8, evalF, DefinedF, (PowerCalc.complexWith E).pow_neg_one, -mul_inv_rev]
      exact ⟨.inl hk, varies_scaled hcs.2.1 hcs.2.2.2 hk⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := LogCalc.offLog E
    simp [rule8, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    replace hF := hF.and hD
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n, env "p" = p at *
    have h := hF.self_of_nhds
    have shift : ∀ v, (offLogPower E).powDefined v p → (offLogPower E).powDefined v (p + -1) := fun v hv => by
      simpa using K.shift_defined _ _ (-1) hv
    have hy : e * (f + g * t) * (e * f + -(d * g))⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K h.1.2)) (inv_ne_zero hcs.1)
    have hS := deriv_add_ln_linear K L a b h.1.1.1.1 h.1.1.1.2
    refine ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, w.2.1⟩, w.1.1.1, shift _ w.1.1.2⟩, .inl (K.ne_zero _ _ w.1.1.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, w.2.1⟩, w.1.1⟩, .inl hcs.2.2.2⟩, ?_⟩⟩
    have hS' := deriv_pow_comp K hS h.1.1.2
    have hU := K.ne_zero _ _ h.1.1.2
    exact deriv_ln_over_parts (C := b * e * n * p) hcs.2.2.2 hy (L.ln _ h.2.1)
      (logDeriv_scaled (ne_zero_of_or K h.1.2)) (hS'.congr_deriv (by
        rw [← sub_eq_add_neg, K.pow_sub_one _ hU]
        ring)) (hΦ.congr_deriv (mul_assoc _ _ _))

/-- Rubi 4.17.3.0, 3.3 #8, with `ln |·|` over ℝ. -/
theorem rule8_real_form_v2fractional_real : rule8_real_form.HoldsFX rule8_real_form.heads .real :=
  ⟨by simp [Supported, rule8_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule8_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n, env "p" = p at *
    have h := hF.self_of_nhds
    have shift : ∀ v, (PowerExt.realWith E).powDefined v p → (PowerExt.realWith E).powDefined v (p + -1) := fun v hv => by
      simpa using K.shift_defined _ _ (-1) hv
    have hy : e * (f + g * t) * (e * f + -(d * g))⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K h.2)) (inv_ne_zero hcs.1)
    have hS := deriv_add_ln_linear K L a b h.1.1.1 h.1.1.2
    refine ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K w.2)) (inv_ne_zero hcs.1)⟩, w.1.1, shift _ w.1.2⟩, .inl (K.ne_zero _ _ w.1.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K w.2)) (inv_ne_zero hcs.1)⟩, w.1⟩, .inl hcs.2.2⟩, ?_⟩⟩
    have hS' := deriv_pow_comp K hS h.1.2
    have hU := K.ne_zero _ _ h.1.2
    exact deriv_ln_over_parts (C := b * e * n * p) hcs.2.2 hy (Real.hasDerivAt_log hy)
      (logDeriv_scaled (ne_zero_of_or K h.2)) (hS'.congr_deriv (by
        rw [← sub_eq_add_neg, K.pow_sub_one _ hU]
        ring)) (hΦ.congr_deriv (mul_assoc _ _ _))⟩

/-- RUBI 3.3 #38, off the branch cuts. -/
theorem rule48_v2fractional_complex : rule48.HoldsFX rule48.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule48.heads])
    (fun E _ => cutThin_of_moves (by decide)) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := LogCalc.offLog E
    simp [rule48, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    replace hF := hF.and hD
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
    have h := hF.self_of_nhds
    refine ⟨hF.mono fun v w => ⟨⟨w.2.1, w.1.1⟩, .inl (K.ne_zero _ _ w.1.1.1)⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => ⟨w.2.1, w.1.1⟩, ?_⟩⟩
    refine ((((L.ln _ h.2.1).fun_mul (deriv_add_ln_linear K L a b h.1.1.1 h.1.1.2)).fun_mul
      (deriv_add_ln_linear K L f g h.1.1.1 h.1.1.2)).fun_add (hΦ.const_mul (e * n)).fun_neg).congr_deriv ?_
    ring

/-- RUBI 3.3 #38, with `ln |·|` over ℝ. -/
theorem rule48_real_form_v2fractional_real : rule48_real_form.HoldsFX rule48_real_form.heads .real :=
  ⟨by simp [Supported, rule48_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule48_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
    have h := hF.self_of_nhds
    refine ⟨hF.mono fun v w => ⟨⟨ne_zero_of_or K w.2, w.1⟩, .inl (K.ne_zero _ _ w.1.1)⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => ⟨ne_zero_of_or K w.2, w.1⟩, ?_⟩⟩
    refine ((((Real.hasDerivAt_log (ne_zero_of_or K h.2)).fun_mul (deriv_add_ln_linear K L a b h.1.1 h.1.2)).fun_mul
      (deriv_add_ln_linear K L f g h.1.1 h.1.2)).fun_add (hΦ.const_mul (e * n)).fun_neg).congr_deriv ?_
    ring⟩

/-- RUBI 3.3 #40, off the branch cuts. -/
theorem rule50_v2fractional_complex : rule50.HoldsFX rule50.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule50.heads])
    (fun E _ => cutThin_of_moves (by decide)) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := LogCalc.offLog E
    simp [rule50, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    replace hF := hF.and hD
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h', env "i" = i, env "j" = j, env "n" = n, env "m" = m at *
    have h := hF.self_of_nhds
    have hw : j * (i + j * t)⁻¹ = e * (d + e * t)⁻¹ := by
      have h1 := K.ne_zero _ _ h.1.1.1.1
      have h2 := K.ne_zero _ _ h.1.1.2.1
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff h2 h1]
      linear_combination -hcs.1
    refine ⟨⟨hF.mono fun v w => ⟨⟨w.2.1, w.1.1.1⟩, .inl (K.ne_zero _ _ w.1.1.1.1)⟩,
      hF.mono fun v w => ⟨⟨w.2.1, w.1.1.2⟩, .inl (K.ne_zero _ _ w.1.1.2.1)⟩⟩, fun Φ h1 h2 =>
      ⟨hF.mono fun v w => ⟨⟨w.2.1, w.1.1.1⟩, w.1.1.2⟩, ?_⟩⟩
    refine (((((L.ln _ h.2.1).fun_mul (deriv_add_ln_linear K L a b h.1.1.1.1 h.1.1.1.2)).fun_mul
      (deriv_add_ln_linear K L f g h.1.1.2.1 h.1.1.2.2)).fun_add (h1.const_mul (e * g * m)).fun_neg).fun_add
        (h2.const_mul (b * j * n)).fun_neg).congr_deriv ?_
    linear_combination (offLog E).ln t * (g * m * (a + b * (offLog E).ln (c * (offLogPower E).pow (d + e * t) n)) -
      b * n * (f + g * (offLog E).ln (h' * (offLogPower E).pow (i + j * t) m))) * hw

/-- RUBI 3.3 #40, with `ln |·|` over ℝ. -/
theorem rule50_real_form_v2fractional_real : rule50_real_form.HoldsFX rule50_real_form.heads .real :=
  ⟨by simp [Supported, rule50_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule50_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h', env "i" = i, env "j" = j, env "n" = n, env "m" = m at *
    have h := hF.self_of_nhds
    have hw : j * (i + j * t)⁻¹ = e * (d + e * t)⁻¹ := by
      have h1 := K.ne_zero _ _ h.1.1.1
      have h2 := K.ne_zero _ _ h.1.2.1
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff h2 h1]
      linear_combination -hcs
    refine ⟨⟨hF.mono fun v w => ⟨⟨ne_zero_of_or K w.2, w.1.1⟩, .inl (K.ne_zero _ _ w.1.1.1)⟩,
      hF.mono fun v w => ⟨⟨ne_zero_of_or K w.2, w.1.2⟩, .inl (K.ne_zero _ _ w.1.2.1)⟩⟩, fun Φ h1 h2 =>
      ⟨hF.mono fun v w => ⟨⟨ne_zero_of_or K w.2, w.1.1⟩, w.1.2⟩, ?_⟩⟩
    refine (((((Real.hasDerivAt_log (ne_zero_of_or K h.2)).fun_mul (deriv_add_ln_linear K L a b h.1.1.1 h.1.1.2)).fun_mul
      (deriv_add_ln_linear K L f g h.1.2.1 h.1.2.2)).fun_add (h1.const_mul (e * g * m)).fun_neg).fun_add
        (h2.const_mul (b * j * n)).fun_neg).congr_deriv ?_
    linear_combination Real.log t * (g * m * (a + b * (Interp.real.withExt E).ln (c * (PowerExt.realWith E).pow (d + e * t) n)) -
      b * n * (f + g * (Interp.real.withExt E).ln (h' * (PowerExt.realWith E).pow (i + j * t) m))) * hw⟩

/-- RUBI 3.3 #43, off the branch cuts. -/
theorem rule53_v2fractional_complex : rule53.HoldsFX rule53.heads .complex :=
  holdsFX_offCut_rec ⟨rfl, rfl, by simp [rule53]⟩ (by simp [Supported, rule53.heads])
    (fun E _ => cutThin_of_moves (by decide)) fun E _ env hcs t hF => by
    have K := PowerCalc.complexWith E
    have K' := (Laws.offLog E).pow
    have L := LogCalc.offLog E
    have nz : ∀ z : ℂ, z ∈ Complex.slitPlane → (Interp.complex.withExt E).lnDefined z :=
      fun _ => Complex.slitPlane_ne_zero
    simp [rule53, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "c" = c, env "d" = d, env "e" = e, env "h" = h', env "i" = i, env "j" = j, env "n" = n, env "m" = m at *
    have h := hF.self_of_nhds
    have hy : i + j * t ≠ 0 := K.ne_zero _ _ h.1.1.2.1
    have hD : HasDerivAt (fun v : ℂ => (Interp.complex.withExt E).ln (h' * (PowerExt.complexWith E).pow (i + j * v) m) + -(m * (Interp.complex.withExt E).ln (i + j * v))) 0 t := by
      have h1 : HasDerivAt (fun v : ℂ => (Interp.complex.withExt E).ln (h' * (PowerExt.complexWith E).pow (i + j * v) m)) (m * (j * (i + j * t)⁻¹)) t :=
        deriv_ln_of_logDeriv L (logDeriv_const_mul h' (logDeriv_pow K (logDeriv_linear hy) h.1.1.2.1)) h.2.2.2
      have h2 : HasDerivAt (fun v : ℂ => (Interp.complex.withExt E).ln (i + j * v)) (j * (i + j * t)⁻¹) t :=
        deriv_ln_of_logDeriv L (logDeriv_linear hy) h.2.1
      exact (h1.fun_add (h2.const_mul m).fun_neg).congr_deriv (by ring)
    refine ⟨⟨hF.mono fun v w => ⟨⟨nz _ w.2.1, w.1.1.1⟩, w.1.2⟩, hF.mono fun v w => ⟨w.1.1.1, w.1.2⟩⟩, fun Φ h1 h2 =>
      ⟨hF.mono fun v w => ⟨nz _ w.2.1, w.1.1.2⟩, ?_⟩⟩
    refine ((h1.const_mul m).fun_add (hD.fun_mul h2)).congr_deriv ?_
    ring

/-- RUBI 3.3 #43, with `ln |·|` over ℝ. -/
theorem rule53_real_form_v2fractional_real : rule53_real_form.HoldsFX rule53_real_form.heads .real :=
  ⟨by simp [Supported, rule53_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule53_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "c" = c, env "d" = d, env "e" = e, env "h" = h', env "i" = i, env "j" = j, env "n" = n, env "m" = m at *
    have h := hF.self_of_nhds
    have hy : i + j * t ≠ 0 := K.ne_zero _ _ h.1.2.1
    have hD : HasDerivAt (fun v : ℝ => (Interp.real.withExt E).ln (h' * (PowerExt.realWith E).pow (i + j * v) m) + -(m * Real.log (i + j * v))) 0 t := by
      have h1 : HasDerivAt (fun v : ℝ => (Interp.real.withExt E).ln (h' * (PowerExt.realWith E).pow (i + j * v) m)) (m * (j * (i + j * t)⁻¹)) t :=
        deriv_ln_of_logDeriv L (logDeriv_const_mul h' (logDeriv_pow K (logDeriv_linear hy) h.1.2.1)) h.1.2.2
      have h2 : HasDerivAt (fun v : ℝ => Real.log (i + j * v)) (j * (i + j * t)⁻¹) t :=
        ((logDeriv_linear hy).log hy).congr_deriv (mul_div_cancel_left₀ _ hy)
      exact (h1.fun_add (h2.const_mul m).fun_neg).congr_deriv (by ring)
    refine ⟨⟨hF.mono fun v w => ⟨⟨K.ne_zero _ _ w.1.2.1, w.1.1⟩, w.2⟩, hF.mono fun v w => ⟨w.1.1, w.2⟩⟩, fun Φ h1 h2 =>
      ⟨hF.mono fun v w => ⟨K.ne_zero _ _ w.1.2.1, w.1.2⟩, ?_⟩⟩
    refine ((h1.const_mul m).fun_add (hD.fun_mul h2)).congr_deriv ?_
    ring⟩

end OSR.Rubi.S3_3
