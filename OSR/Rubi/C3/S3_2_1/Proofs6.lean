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

/-- RUBI 3.2.1 #11, off the branch cuts. -/
theorem rule12_logRatioOverLinear_v2fractional_complex : rule12_logRatioOverLinear.HoldsFX rule12_logRatioOverLinear.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule12_logRatioOverLinear.heads])
    (fun E _ => cutThin_of_moves (by decide)) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have A' := (Laws.offLog E).alg
    have L := LogCalc.offLog E
    simp [rule12_logRatioOverLinear, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
    obtain ⟨h0, hg, hn⟩ := hcs
    have h := (hF.and hD).self_of_nhds
    have hu : a + b * t ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.1.2)
    have hv : c + d * t ≠ 0 := ne_zero_of_or K h.1.1.1.1
    have hf := ne_zero_of_or K h.1.2
    have hV := (((deriv_ln_ratio K L hu hv h.1.1.1.2 h.1.1.2).const_mul B).const_add A).congr_deriv
      (show _ = -(-(b * B * n) * (a + b * t)⁻¹ + B * d * n * (c + d * t)⁻¹) by ring)
    have hl := L.ln _ (show (offLog E).lnDefined _ from h.2.1)
    refine ⟨⟨(hF.and hD).mono fun v h => ⟨(show (offLog E).lnDefined _ from h.2.1), .inl (left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.1.2))⟩, (hF.and hD).mono fun v h => ⟨(show (offLog E).lnDefined _ from h.2.1), .inl (ne_zero_of_or K h.1.1.1.1)⟩⟩,
      fun Φ h₁ h₂ => ⟨(hF.and hD).mono fun v h => ⟨⟨(show (offLog E).lnDefined _ from h.2.1), h.1.1⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_form (deriv_ln_linear_parts hg hf hl hV h₁ h₂) (fun v => by ring) ?_
    rfl

/-- RUBI 3.2.1 #11, with `ln |·|` over ℝ. -/
theorem rule12_logRatioOverLinear_real_form_v2fractional_real : rule12_logRatioOverLinear_real_form.HoldsFX rule12_logRatioOverLinear_real_form.heads .real :=
  ⟨by simp [Supported, rule12_logRatioOverLinear_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have A' := PowerAlg.realWith E
    have L := LogCalc.realWith E
    simp [rule12_logRatioOverLinear_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
    have hg := hcs
    have h := hF.self_of_nhds
    have hu : a + b * t ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2)
    have hv : c + d * t ≠ 0 := ne_zero_of_or K h.1.1.1
    have hf := ne_zero_of_or K h.2
    have hV := (((deriv_ln_ratio K L hu hv h.1.1.2 h.1.2).const_mul B).const_add A).congr_deriv
      (show _ = -(-(b * B * n) * (a + b * t)⁻¹ + B * d * n * (c + d * t)⁻¹) by ring)
    have hl := Real.hasDerivAt_log hf
    refine ⟨⟨hF.mono fun v h => ⟨ne_zero_of_or K h.2, .inl (left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2))⟩, hF.mono fun v h => ⟨ne_zero_of_or K h.2, .inl (ne_zero_of_or K h.1.1.1)⟩⟩,
      fun Φ h₁ h₂ => ⟨hF.mono fun v h => ⟨⟨ne_zero_of_or K h.2, h.1⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_form (deriv_ln_linear_parts hg hf hl hV h₁ h₂) (fun v => by ring) ?_
    rfl⟩

/-- Rubi 4.17.3.0, 3.2.1 #12, off the branch cuts. -/
theorem rule12_v2fractional_complex : rule12.HoldsFX rule12.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule12.heads])
    (fun E _ => cutThin_of_moves (by decide)) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have A' := (Laws.offLog E).alg
    have L := LogCalc.offLog E
    simp [rule12, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
    obtain ⟨h0, hg, hn⟩ := hcs
    have h := (hF.and hD).self_of_nhds
    have hu : a + b * t ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.1.2)
    have hv : c + d * t ≠ 0 := ne_zero_of_or K h.1.1.1.1
    have hf := ne_zero_of_or K h.1.2
    have hV := (((deriv_ln_ratio K L hu hv h.1.1.1.2 h.1.1.2).const_mul B).const_add A).congr_deriv
      (show _ = -(-(b * B * n) * (a + b * t)⁻¹ + B * d * n * (c + d * t)⁻¹) by ring)
    have hl := L.ln _ (show (offLog E).lnDefined _ from h.2.1)
    refine ⟨⟨(hF.and hD).mono fun v h => ⟨(show (offLog E).lnDefined _ from h.2.1), .inl (left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.1.2))⟩, (hF.and hD).mono fun v h => ⟨(show (offLog E).lnDefined _ from h.2.1), .inl (ne_zero_of_or K h.1.1.1.1)⟩⟩,
      fun Φ h₁ h₂ => ⟨(hF.and hD).mono fun v h => ⟨⟨(show (offLog E).lnDefined _ from h.2.1), h.1.1⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_form (deriv_ln_linear_parts hg hf hl hV h₁ h₂) (fun v => by ring) ?_
    rfl

/-- Rubi 4.17.3.0, 3.2.1 #12, with `ln |·|` over ℝ. -/
theorem rule12_real_form_v2fractional_real : rule12_real_form.HoldsFX rule12_real_form.heads .real :=
  ⟨by simp [Supported, rule12_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have A' := PowerAlg.realWith E
    have L := LogCalc.realWith E
    simp [rule12_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
    have hg := hcs
    have h := hF.self_of_nhds
    have hu : a + b * t ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2)
    have hv : c + d * t ≠ 0 := ne_zero_of_or K h.1.1.1
    have hf := ne_zero_of_or K h.2
    have hV := (((deriv_ln_ratio K L hu hv h.1.1.2 h.1.2).const_mul B).const_add A).congr_deriv
      (show _ = -(-(b * B * n) * (a + b * t)⁻¹ + B * d * n * (c + d * t)⁻¹) by ring)
    have hl := Real.hasDerivAt_log hf
    refine ⟨⟨hF.mono fun v h => ⟨ne_zero_of_or K h.2, .inl (left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2))⟩, hF.mono fun v h => ⟨ne_zero_of_or K h.2, .inl (ne_zero_of_or K h.1.1.1)⟩⟩,
      fun Φ h₁ h₂ => ⟨hF.mono fun v h => ⟨⟨ne_zero_of_or K h.2, h.1⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_form (deriv_ln_linear_parts hg hf hl hV h₁ h₂) (fun v => by ring) ?_
    rfl⟩

/-- RUBI 3.2.1 #12, off the branch cuts. -/
theorem rule13_listRule12_v2fractional_complex : rule13_listRule12.HoldsFX rule13_listRule12.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule13_listRule12.heads])
    (fun E _ => cutThin_of_varies fun env hcs t hF e he => by
      have K := PowerCalc.complexWith E
      simp [rule13_listRule12, CondF, DefinedF, evalF, K.pow_neg_one] at hcs hF
      have hu := hF.1.1.1.mono fun v h => K.ne_zero _ _ h
      have hv := hF.1.1.2.mono fun v h => K.ne_zero _ _ h
      rcases List.mem_cons.1 he with rfl | he
      · simp [rule13_listRule12, evalF, DefinedF]
        exact ((Varies.var t).const_mul hcs.2.2.1).const_add _
      obtain rfl := List.mem_singleton.1 he
      simp [rule13_listRule12, evalF, DefinedF, K.pow_neg_one, -mul_inv_rev]
      exact ⟨hF.1.1, varies_two_powers hcs.2.1 hcs.2.2.2 hcs.1 (((hF.1.1.1.and hF.1.1.2).and hF.1.2).mono fun _ h => h)⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have A' := (Laws.offLog E).alg
    have L := LogCalc.offLog E
    simp [rule13_listRule12, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    have hmn := hcs.1
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n, env "mn" = m at *
    obtain ⟨-, h0, hg, hn⟩ := hcs
    have h := (hF.and hD).self_of_nhds
    have hu : a + b * t ≠ 0 := K.ne_zero _ _ h.1.1.1.1
    have hv : c + d * t ≠ 0 := K.ne_zero _ _ h.1.1.1.2
    have hf := ne_zero_of_or K h.1.2
    have hE := (pow_of_add_eq_zero A' hmn h.1.1.1.2).2
    have hV := (((deriv_ln_quotient K A' L (quotient_defined A' hmn h.1.1.1 h.1.1.2).1.1 (quotient_defined A' hmn h.1.1.1 h.1.1.2).1.2.1 (quotient_defined A' hmn h.1.1.1 h.1.1.2).2).const_mul B).const_add A).congr_deriv
      (show _ = -(-(b * B * n) * (a + b * t)⁻¹ + B * d * n * (c + d * t)⁻¹) by ring)
    have hl := L.ln _ (show (offLog E).lnDefined _ from h.2.1)
    refine ⟨⟨(hF.and hD).mono fun v h => ⟨(show (offLog E).lnDefined _ from h.2.1), .inl (K.ne_zero _ _ h.1.1.1.1)⟩, (hF.and hD).mono fun v h => ⟨(show (offLog E).lnDefined _ from h.2.1), .inl (K.ne_zero _ _ h.1.1.1.2)⟩⟩,
      fun Φ h₁ h₂ => ⟨(hF.and hD).mono fun v h => ⟨⟨(show (offLog E).lnDefined _ from h.2.1), quotient_defined A' hmn h.1.1.1 h.1.1.2⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_form (deriv_ln_linear_parts hg hf hl hV h₁ h₂) (fun v => by ring) ?_
    rw [hE]

/-- RUBI 3.2.1 #12, with `ln |·|` over ℝ. -/
theorem rule13_listRule12_real_form_v2fractional_real : rule13_listRule12_real_form.HoldsFX rule13_listRule12_real_form.heads .real :=
  ⟨by simp [Supported, rule13_listRule12_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have A' := PowerAlg.realWith E
    have L := LogCalc.realWith E
    simp [rule13_listRule12_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hcs hF ⊢
    have hmn := hcs.1
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n, env "mn" = m at *
    obtain ⟨-, hg⟩ := hcs
    have h := hF.self_of_nhds
    have hu : a + b * t ≠ 0 := K.ne_zero _ _ h.1.1.1
    have hv : c + d * t ≠ 0 := K.ne_zero _ _ h.1.1.2
    have hf := ne_zero_of_or K h.2
    have hE := (pow_of_add_eq_zero A' hmn h.1.1.2).2
    have hV := (((deriv_ln_quotient K A' L (quotient_defined A' hmn h.1.1 h.1.2).1.1 (quotient_defined A' hmn h.1.1 h.1.2).1.2.1 (quotient_defined A' hmn h.1.1 h.1.2).2).const_mul B).const_add A).congr_deriv
      (show _ = -(-(b * B * n) * (a + b * t)⁻¹ + B * d * n * (c + d * t)⁻¹) by ring)
    have hl := Real.hasDerivAt_log hf
    refine ⟨⟨hF.mono fun v h => ⟨ne_zero_of_or K h.2, .inl (K.ne_zero _ _ h.1.1.1)⟩, hF.mono fun v h => ⟨ne_zero_of_or K h.2, .inl (K.ne_zero _ _ h.1.1.2)⟩⟩,
      fun Φ h₁ h₂ => ⟨hF.mono fun v h => ⟨⟨ne_zero_of_or K h.2, quotient_defined A' hmn h.1.1 h.1.2⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_form (deriv_ln_linear_parts hg hf hl hV h₁ h₂) (fun v => by ring) ?_
    rw [hE]⟩

/-- Rubi 4.17.3.0, 3.2.1 #13, off the branch cuts. -/
theorem rule13_v2fractional_complex : rule13.HoldsFX rule13.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule13.heads])
    (fun E _ => cutThin_of_varies fun env hcs t hF e he => by
      have K := PowerCalc.complexWith E
      simp [rule13, CondF, DefinedF, evalF, K.pow_neg_one] at hcs hF
      have hu := hF.1.1.1.mono fun v h => K.ne_zero _ _ h
      have hv := hF.1.1.2.mono fun v h => K.ne_zero _ _ h
      rcases List.mem_cons.1 he with rfl | he
      · simp [rule13, evalF, DefinedF]
        exact ((Varies.var t).const_mul hcs.2.2.1).const_add _
      obtain rfl := List.mem_singleton.1 he
      simp [rule13, evalF, DefinedF, K.pow_neg_one, -mul_inv_rev]
      exact ⟨hF.1.1, varies_two_powers hcs.2.1 hcs.2.2.2 hcs.1 (((hF.1.1.1.and hF.1.1.2).and hF.1.2).mono fun _ h => h)⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have A' := (Laws.offLog E).alg
    have L := LogCalc.offLog E
    simp [rule13, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    have hmn := hcs.1
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n, env "mn" = m at *
    obtain ⟨-, h0, hg, hn⟩ := hcs
    have h := (hF.and hD).self_of_nhds
    have hu : a + b * t ≠ 0 := K.ne_zero _ _ h.1.1.1.1
    have hv : c + d * t ≠ 0 := K.ne_zero _ _ h.1.1.1.2
    have hf := ne_zero_of_or K h.1.2
    have hE := (pow_of_add_eq_zero A' hmn h.1.1.1.2).2
    have hV := (((deriv_ln_quotient K A' L (quotient_defined A' hmn h.1.1.1 h.1.1.2).1.1 (quotient_defined A' hmn h.1.1.1 h.1.1.2).1.2.1 (quotient_defined A' hmn h.1.1.1 h.1.1.2).2).const_mul B).const_add A).congr_deriv
      (show _ = -(-(b * B * n) * (a + b * t)⁻¹ + B * d * n * (c + d * t)⁻¹) by ring)
    have hl := L.ln _ (show (offLog E).lnDefined _ from h.2.1)
    refine ⟨⟨(hF.and hD).mono fun v h => ⟨(show (offLog E).lnDefined _ from h.2.1), .inl (K.ne_zero _ _ h.1.1.1.1)⟩, (hF.and hD).mono fun v h => ⟨(show (offLog E).lnDefined _ from h.2.1), .inl (K.ne_zero _ _ h.1.1.1.2)⟩⟩,
      fun Φ h₁ h₂ => ⟨(hF.and hD).mono fun v h => ⟨⟨(show (offLog E).lnDefined _ from h.2.1), quotient_defined A' hmn h.1.1.1 h.1.1.2⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_form (deriv_ln_linear_parts hg hf hl hV h₁ h₂) (fun v => by ring) ?_
    rw [hE]

/-- Rubi 4.17.3.0, 3.2.1 #13, with `ln |·|` over ℝ. -/
theorem rule13_real_form_v2fractional_real : rule13_real_form.HoldsFX rule13_real_form.heads .real :=
  ⟨by simp [Supported, rule13_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have A' := PowerAlg.realWith E
    have L := LogCalc.realWith E
    simp [rule13_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hcs hF ⊢
    have hmn := hcs.1
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n, env "mn" = m at *
    obtain ⟨-, hg⟩ := hcs
    have h := hF.self_of_nhds
    have hu : a + b * t ≠ 0 := K.ne_zero _ _ h.1.1.1
    have hv : c + d * t ≠ 0 := K.ne_zero _ _ h.1.1.2
    have hf := ne_zero_of_or K h.2
    have hE := (pow_of_add_eq_zero A' hmn h.1.1.2).2
    have hV := (((deriv_ln_quotient K A' L (quotient_defined A' hmn h.1.1 h.1.2).1.1 (quotient_defined A' hmn h.1.1 h.1.2).1.2.1 (quotient_defined A' hmn h.1.1 h.1.2).2).const_mul B).const_add A).congr_deriv
      (show _ = -(-(b * B * n) * (a + b * t)⁻¹ + B * d * n * (c + d * t)⁻¹) by ring)
    have hl := Real.hasDerivAt_log hf
    refine ⟨⟨hF.mono fun v h => ⟨ne_zero_of_or K h.2, .inl (K.ne_zero _ _ h.1.1.1)⟩, hF.mono fun v h => ⟨ne_zero_of_or K h.2, .inl (K.ne_zero _ _ h.1.1.2)⟩⟩,
      fun Φ h₁ h₂ => ⟨hF.mono fun v h => ⟨⟨ne_zero_of_or K h.2, quotient_defined A' hmn h.1.1 h.1.2⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_form (deriv_ln_linear_parts hg hf hl hV h₁ h₂) (fun v => by ring) ?_
    rw [hE]⟩

end OSR.Rubi.S3_2_1
