module

public import OSR.Rubi.C3.S3_2_1.Stated
public import OSR.Rubi.C3.S3_2_1.Stated2
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.EllipticPiFactor
public import OSR.Toolkit.LogarithmRatios
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.1: integration by parts -/

namespace OSR.Rubi.S3_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.2.1 #7, off the branch cuts. -/
theorem rule8_v2fractional_complex : rule8.HoldsFX rule8.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule8.heads])
    (fun E _ => cutThin_add (by decide) fun env hcs t hF => by
      have K := PowerCalc.complexWith E
      simp [rule8, CondF, DefinedF, evalF, K.pow_neg_one] at hcs hF
      have hu := hF.1.1.2.mono fun v h => left_ne_zero_of_mul (K.ne_zero _ _ h)
      have hv := hF.1.1.1.mono fun v h => ne_zero_of_or K h
      simp [rule8, evalF, DefinedF, K.pow_neg_one, -mul_inv_rev]
      exact ⟨hu.mono fun v h => .inl ⟨hcs.2.2.2.1, h⟩, varies_reciprocal hcs.2.2.1 hcs.2.2.2.1 (r := env "a" * env "d" + -(env "b" * env "c")) (fun h => hcs.1 (by linear_combination -h)) hu⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have A' := (Laws.offLog E).alg
    have L := LogCalc.offLog E
    simp [rule8, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
    obtain ⟨h0, hq, hb, hd, hn⟩ := hcs
    have hr : a * d + -(b * c) ≠ 0 := fun h => h0 (by linear_combination -h)
    have h := (hF.and hD).self_of_nhds
    have hu : a + b * t ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.1.2)
    have hv : c + d * t ≠ 0 := ne_zero_of_or K h.1.1.1.1
    have hf := ne_zero_of_or K h.1.2
    have hY : f + g * t = g * b⁻¹ * (a + b * t) := linear_multiple t hb hq
    have hg : g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hY ▸ hf))
    have hV := (((deriv_ln_ratio K L hu hv h.1.1.1.2 h.1.1.2).const_mul B).const_add A).congr_deriv
      (show _ = B * n * (b * c + -(a * d)) * ((a + b * t) * (c + d * t))⁻¹ by
        rw [ratio_difference hu hv]
        ring)
    have hl := L.ln _ (show (offLog E).lnDefined _ from h.2.1)
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨.inl ⟨hd, left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.1.2)⟩, (show (offLog E).lnDefined _ from h.2.1)⟩, .inl ⟨left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.1.2), ne_zero_of_or K h.1.1.1.1⟩⟩,
      fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ⟨⟨⟨.inl ⟨hd, left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.1.2)⟩, (show (offLog E).lnDefined _ from h.2.1)⟩, h.1.1⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_form (deriv_ln_reciprocal_parts (g := g) hu hd hr hl hV hΦ) (fun v => by ring) ?_
    rw [hY]
    congr 1
    field_simp

/-- RUBI 3.2.1 #7, with `ln |·|` over ℝ. -/
theorem rule8_real_form_v2fractional_real : rule8_real_form.HoldsFX rule8_real_form.heads .real :=
  ⟨by simp [Supported, rule8_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have A' := PowerAlg.realWith E
    have L := LogCalc.realWith E
    simp [rule8_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
    obtain ⟨h0, hq, hb, hd⟩ := hcs
    have hr : a * d + -(b * c) ≠ 0 := fun h => h0 (by linear_combination -h)
    have h := hF.self_of_nhds
    have hu : a + b * t ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2)
    have hv : c + d * t ≠ 0 := ne_zero_of_or K h.1.1.1
    have hf := ne_zero_of_or K h.2
    have hY : f + g * t = g * b⁻¹ * (a + b * t) := linear_multiple t hb hq
    have hg : g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hY ▸ hf))
    have hV := (((deriv_ln_ratio K L hu hv h.1.1.2 h.1.2).const_mul B).const_add A).congr_deriv
      (show _ = B * n * (b * c + -(a * d)) * ((a + b * t) * (c + d * t))⁻¹ by
        rw [ratio_difference hu hv]
        ring)
    have hl := Real.hasDerivAt_log (mul_ne_zero hr (inv_ne_zero (mul_ne_zero hd hu)))
    refine ⟨hF.mono fun v h => ⟨⟨.inl ⟨hd, left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2)⟩, mul_ne_zero hr (inv_ne_zero (mul_ne_zero hd (left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2))))⟩, .inl ⟨left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2), ne_zero_of_or K h.1.1.1⟩⟩,
      fun Φ hΦ => ⟨hF.mono fun v h => ⟨⟨⟨.inl ⟨hd, left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2)⟩, mul_ne_zero hr (inv_ne_zero (mul_ne_zero hd (left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2))))⟩, h.1⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_form (deriv_ln_reciprocal_parts (g := g) hu hd hr hl hV hΦ) (fun v => by ring) ?_
    rw [hY]
    congr 1
    field_simp⟩

/-- RUBI 3.2.1 #8, off the branch cuts. -/
theorem rule9_v2fractional_complex : rule9.HoldsFX rule9.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule9.heads])
    (fun E _ => cutThin_of_varies fun env hcs t hF e he => by
      have K := PowerCalc.complexWith E
      simp [rule9, CondF, DefinedF, evalF, K.pow_neg_one] at hcs hF
      have hu := hF.1.1.1.mono fun v h => K.ne_zero _ _ h
      have hv := hF.1.1.2.mono fun v h => K.ne_zero _ _ h
      rcases List.mem_cons.1 he with rfl | he
      · simp [rule9, evalF, DefinedF, K.pow_neg_one, -mul_inv_rev]
        exact ⟨hu.mono fun v h => .inl ⟨hcs.2.2.2.2.1, h⟩, varies_reciprocal hcs.2.2.2.1 hcs.2.2.2.2.1 (r := env "a" * env "d" + -(env "b" * env "c")) (fun h => hcs.2.1 (by linear_combination -h)) hu⟩
      obtain rfl := List.mem_singleton.1 he
      simp [rule9, evalF, DefinedF, K.pow_neg_one, -mul_inv_rev]
      exact ⟨hF.1.1, varies_two_powers hcs.2.1 hcs.2.2.2.2.2 hcs.1 (((hF.1.1.1.and hF.1.1.2).and hF.1.2).mono fun _ h => h)⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have A' := (Laws.offLog E).alg
    have L := LogCalc.offLog E
    simp [rule9, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    have hmn := hcs.1
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n, env "mn" = m at *
    obtain ⟨-, h0, hq, hb, hd, hn⟩ := hcs
    have hr : a * d + -(b * c) ≠ 0 := fun h => h0 (by linear_combination -h)
    have h := (hF.and hD).self_of_nhds
    have hu : a + b * t ≠ 0 := K.ne_zero _ _ h.1.1.1.1
    have hv : c + d * t ≠ 0 := K.ne_zero _ _ h.1.1.1.2
    have hf := ne_zero_of_or K h.1.2
    have hY : f + g * t = g * b⁻¹ * (a + b * t) := linear_multiple t hb hq
    have hg : g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hY ▸ hf))
    have hE := (pow_of_add_eq_zero A' hmn h.1.1.1.2).2
    have hV := (((deriv_ln_quotient K A' L (quotient_defined A' hmn h.1.1.1 h.1.1.2).1.1 (quotient_defined A' hmn h.1.1.1 h.1.1.2).1.2.1 (quotient_defined A' hmn h.1.1.1 h.1.1.2).2).const_mul B).const_add A).congr_deriv
      (show _ = B * n * (b * c + -(a * d)) * ((a + b * t) * (c + d * t))⁻¹ by
        rw [ratio_difference hu hv]
        ring)
    have hl := L.ln _ (show (offLog E).lnDefined _ from h.2.1)
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨.inl ⟨hd, K.ne_zero _ _ h.1.1.1.1⟩, (show (offLog E).lnDefined _ from h.2.1)⟩, .inl ⟨K.ne_zero _ _ h.1.1.1.1, K.ne_zero _ _ h.1.1.1.2⟩⟩,
      fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ⟨⟨⟨.inl ⟨hd, K.ne_zero _ _ h.1.1.1.1⟩, (show (offLog E).lnDefined _ from h.2.1)⟩, quotient_defined A' hmn h.1.1.1 h.1.1.2⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_form (deriv_ln_reciprocal_parts (g := g) hu hd hr hl hV hΦ) (fun v => by ring) ?_
    rw [hY, hE]
    congr 1
    field_simp

/-- RUBI 3.2.1 #8, with `ln |·|` over ℝ. -/
theorem rule9_real_form_v2fractional_real : rule9_real_form.HoldsFX rule9_real_form.heads .real :=
  ⟨by simp [Supported, rule9_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have A' := PowerAlg.realWith E
    have L := LogCalc.realWith E
    simp [rule9_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hcs hF ⊢
    have hmn := hcs.1
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n, env "mn" = m at *
    obtain ⟨-, h0, hq, hb, hd⟩ := hcs
    have hr : a * d + -(b * c) ≠ 0 := fun h => h0 (by linear_combination -h)
    have h := hF.self_of_nhds
    have hu : a + b * t ≠ 0 := K.ne_zero _ _ h.1.1.1
    have hv : c + d * t ≠ 0 := K.ne_zero _ _ h.1.1.2
    have hf := ne_zero_of_or K h.2
    have hY : f + g * t = g * b⁻¹ * (a + b * t) := linear_multiple t hb hq
    have hg : g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hY ▸ hf))
    have hE := (pow_of_add_eq_zero A' hmn h.1.1.2).2
    have hV := (((deriv_ln_quotient K A' L (quotient_defined A' hmn h.1.1 h.1.2).1.1 (quotient_defined A' hmn h.1.1 h.1.2).1.2.1 (quotient_defined A' hmn h.1.1 h.1.2).2).const_mul B).const_add A).congr_deriv
      (show _ = B * n * (b * c + -(a * d)) * ((a + b * t) * (c + d * t))⁻¹ by
        rw [ratio_difference hu hv]
        ring)
    have hl := Real.hasDerivAt_log (mul_ne_zero hr (inv_ne_zero (mul_ne_zero hd hu)))
    refine ⟨hF.mono fun v h => ⟨⟨.inl ⟨hd, K.ne_zero _ _ h.1.1.1⟩, mul_ne_zero hr (inv_ne_zero (mul_ne_zero hd (K.ne_zero _ _ h.1.1.1)))⟩, .inl ⟨K.ne_zero _ _ h.1.1.1, K.ne_zero _ _ h.1.1.2⟩⟩,
      fun Φ hΦ => ⟨hF.mono fun v h => ⟨⟨⟨.inl ⟨hd, K.ne_zero _ _ h.1.1.1⟩, mul_ne_zero hr (inv_ne_zero (mul_ne_zero hd (K.ne_zero _ _ h.1.1.1)))⟩, quotient_defined A' hmn h.1.1 h.1.2⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_form (deriv_ln_reciprocal_parts (g := g) hu hd hr hl hV hΦ) (fun v => by ring) ?_
    rw [hY, hE]
    congr 1
    field_simp⟩

/-- RUBI 3.2.1 #9, off the branch cuts. -/
theorem rule10_v2fractional_complex : rule10.HoldsFX rule10.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule10.heads])
    (fun E _ => cutThin_add (by decide) fun env hcs t hF => by
      have K := PowerCalc.complexWith E
      simp [rule10, CondF, DefinedF, evalF, K.pow_neg_one] at hcs hF
      have hu := hF.1.1.2.mono fun v h => left_ne_zero_of_mul (K.ne_zero _ _ h)
      have hv := hF.1.1.1.mono fun v h => ne_zero_of_or K h
      simp [rule10, evalF, DefinedF, K.pow_neg_one, -mul_inv_rev]
      exact ⟨hv.mono fun v h => .inl ⟨hcs.2.2.1, h⟩, varies_reciprocal hcs.2.2.2.1 hcs.2.2.1 hcs.1 hv⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have A' := (Laws.offLog E).alg
    have L := LogCalc.offLog E
    simp [rule10, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
    obtain ⟨h0, hq, hb, hd, hn⟩ := hcs
    have h := (hF.and hD).self_of_nhds
    have hu : a + b * t ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.1.2)
    have hv : c + d * t ≠ 0 := ne_zero_of_or K h.1.1.1.1
    have hf := ne_zero_of_or K h.1.2
    have hY : f + g * t = g * d⁻¹ * (c + d * t) := linear_multiple t hd hq
    have hg : g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hY ▸ hf))
    have hV := (((deriv_ln_ratio K L hu hv h.1.1.1.2 h.1.1.2).const_mul B).const_add A).congr_deriv
      (show _ = B * n * (b * c + -(a * d)) * ((a + b * t) * (c + d * t))⁻¹ by
        rw [ratio_difference hu hv]
        ring)
    have hl := L.ln _ (show (offLog E).lnDefined _ from h.2.1)
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨.inl ⟨hb, ne_zero_of_or K h.1.1.1.1⟩, (show (offLog E).lnDefined _ from h.2.1)⟩, .inl ⟨left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.1.2), ne_zero_of_or K h.1.1.1.1⟩⟩,
      fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ⟨⟨⟨.inl ⟨hb, ne_zero_of_or K h.1.1.1.1⟩, (show (offLog E).lnDefined _ from h.2.1)⟩, h.1.1⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_form (deriv_ln_reciprocal_parts (g := g) hv hb h0 hl hV hΦ) (fun v => by ring) ?_
    rw [hY]
    congr 1
    field_simp

/-- RUBI 3.2.1 #9, with `ln |·|` over ℝ. -/
theorem rule10_real_form_v2fractional_real : rule10_real_form.HoldsFX rule10_real_form.heads .real :=
  ⟨by simp [Supported, rule10_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have A' := PowerAlg.realWith E
    have L := LogCalc.realWith E
    simp [rule10_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
    obtain ⟨h0, hq, hb, hd⟩ := hcs
    have h := hF.self_of_nhds
    have hu : a + b * t ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2)
    have hv : c + d * t ≠ 0 := ne_zero_of_or K h.1.1.1
    have hf := ne_zero_of_or K h.2
    have hY : f + g * t = g * d⁻¹ * (c + d * t) := linear_multiple t hd hq
    have hg : g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hY ▸ hf))
    have hV := (((deriv_ln_ratio K L hu hv h.1.1.2 h.1.2).const_mul B).const_add A).congr_deriv
      (show _ = B * n * (b * c + -(a * d)) * ((a + b * t) * (c + d * t))⁻¹ by
        rw [ratio_difference hu hv]
        ring)
    have hl := Real.hasDerivAt_log (mul_ne_zero h0 (inv_ne_zero (mul_ne_zero hb hv)))
    refine ⟨hF.mono fun v h => ⟨⟨.inl ⟨hb, ne_zero_of_or K h.1.1.1⟩, mul_ne_zero h0 (inv_ne_zero (mul_ne_zero hb (ne_zero_of_or K h.1.1.1)))⟩, .inl ⟨left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2), ne_zero_of_or K h.1.1.1⟩⟩,
      fun Φ hΦ => ⟨hF.mono fun v h => ⟨⟨⟨.inl ⟨hb, ne_zero_of_or K h.1.1.1⟩, mul_ne_zero h0 (inv_ne_zero (mul_ne_zero hb (ne_zero_of_or K h.1.1.1)))⟩, h.1⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_form (deriv_ln_reciprocal_parts (g := g) hv hb h0 hl hV hΦ) (fun v => by ring) ?_
    rw [hY]
    congr 1
    field_simp⟩

/-- RUBI 3.2.1 #10, off the branch cuts. -/
theorem rule11_v2fractional_complex : rule11.HoldsFX rule11.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule11.heads])
    (fun E _ => cutThin_of_varies fun env hcs t hF e he => by
      have K := PowerCalc.complexWith E
      simp [rule11, CondF, DefinedF, evalF, K.pow_neg_one] at hcs hF
      have hu := hF.1.1.1.mono fun v h => K.ne_zero _ _ h
      have hv := hF.1.1.2.mono fun v h => K.ne_zero _ _ h
      rcases List.mem_cons.1 he with rfl | he
      · simp [rule11, evalF, DefinedF, K.pow_neg_one, -mul_inv_rev]
        exact ⟨hv.mono fun v h => .inl ⟨hcs.2.2.2.1, h⟩, varies_reciprocal hcs.2.2.2.2.1 hcs.2.2.2.1 hcs.2.1 hv⟩
      obtain rfl := List.mem_singleton.1 he
      simp [rule11, evalF, DefinedF, K.pow_neg_one, -mul_inv_rev]
      exact ⟨hF.1.1, varies_two_powers hcs.2.1 hcs.2.2.2.2.2 hcs.1 (((hF.1.1.1.and hF.1.1.2).and hF.1.2).mono fun _ h => h)⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have A' := (Laws.offLog E).alg
    have L := LogCalc.offLog E
    simp [rule11, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    have hmn := hcs.1
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n, env "mn" = m at *
    obtain ⟨-, h0, hq, hb, hd, hn⟩ := hcs
    have h := (hF.and hD).self_of_nhds
    have hu : a + b * t ≠ 0 := K.ne_zero _ _ h.1.1.1.1
    have hv : c + d * t ≠ 0 := K.ne_zero _ _ h.1.1.1.2
    have hf := ne_zero_of_or K h.1.2
    have hY : f + g * t = g * d⁻¹ * (c + d * t) := linear_multiple t hd hq
    have hg : g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hY ▸ hf))
    have hE := (pow_of_add_eq_zero A' hmn h.1.1.1.2).2
    have hV := (((deriv_ln_quotient K A' L (quotient_defined A' hmn h.1.1.1 h.1.1.2).1.1 (quotient_defined A' hmn h.1.1.1 h.1.1.2).1.2.1 (quotient_defined A' hmn h.1.1.1 h.1.1.2).2).const_mul B).const_add A).congr_deriv
      (show _ = B * n * (b * c + -(a * d)) * ((a + b * t) * (c + d * t))⁻¹ by
        rw [ratio_difference hu hv]
        ring)
    have hl := L.ln _ (show (offLog E).lnDefined _ from h.2.1)
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨.inl ⟨hb, K.ne_zero _ _ h.1.1.1.2⟩, (show (offLog E).lnDefined _ from h.2.1)⟩, .inl ⟨K.ne_zero _ _ h.1.1.1.1, K.ne_zero _ _ h.1.1.1.2⟩⟩,
      fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ⟨⟨⟨.inl ⟨hb, K.ne_zero _ _ h.1.1.1.2⟩, (show (offLog E).lnDefined _ from h.2.1)⟩, quotient_defined A' hmn h.1.1.1 h.1.1.2⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_form (deriv_ln_reciprocal_parts (g := g) hv hb h0 hl hV hΦ) (fun v => by ring) ?_
    rw [hY, hE]
    congr 1
    field_simp

/-- RUBI 3.2.1 #10, with `ln |·|` over ℝ. -/
theorem rule11_real_form_v2fractional_real : rule11_real_form.HoldsFX rule11_real_form.heads .real :=
  ⟨by simp [Supported, rule11_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have A' := PowerAlg.realWith E
    have L := LogCalc.realWith E
    simp [rule11_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hcs hF ⊢
    have hmn := hcs.1
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n, env "mn" = m at *
    obtain ⟨-, h0, hq, hb, hd⟩ := hcs
    have h := hF.self_of_nhds
    have hu : a + b * t ≠ 0 := K.ne_zero _ _ h.1.1.1
    have hv : c + d * t ≠ 0 := K.ne_zero _ _ h.1.1.2
    have hf := ne_zero_of_or K h.2
    have hY : f + g * t = g * d⁻¹ * (c + d * t) := linear_multiple t hd hq
    have hg : g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hY ▸ hf))
    have hE := (pow_of_add_eq_zero A' hmn h.1.1.2).2
    have hV := (((deriv_ln_quotient K A' L (quotient_defined A' hmn h.1.1 h.1.2).1.1 (quotient_defined A' hmn h.1.1 h.1.2).1.2.1 (quotient_defined A' hmn h.1.1 h.1.2).2).const_mul B).const_add A).congr_deriv
      (show _ = B * n * (b * c + -(a * d)) * ((a + b * t) * (c + d * t))⁻¹ by
        rw [ratio_difference hu hv]
        ring)
    have hl := Real.hasDerivAt_log (mul_ne_zero h0 (inv_ne_zero (mul_ne_zero hb hv)))
    refine ⟨hF.mono fun v h => ⟨⟨.inl ⟨hb, K.ne_zero _ _ h.1.1.2⟩, mul_ne_zero h0 (inv_ne_zero (mul_ne_zero hb (K.ne_zero _ _ h.1.1.2)))⟩, .inl ⟨K.ne_zero _ _ h.1.1.1, K.ne_zero _ _ h.1.1.2⟩⟩,
      fun Φ hΦ => ⟨hF.mono fun v h => ⟨⟨⟨.inl ⟨hb, K.ne_zero _ _ h.1.1.2⟩, mul_ne_zero h0 (inv_ne_zero (mul_ne_zero hb (K.ne_zero _ _ h.1.1.2)))⟩, quotient_defined A' hmn h.1.1 h.1.2⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_form (deriv_ln_reciprocal_parts (g := g) hv hb h0 hl hV hΦ) (fun v => by ring) ?_
    rw [hY, hE]
    congr 1
    field_simp⟩

end OSR.Rubi.S3_2_1
