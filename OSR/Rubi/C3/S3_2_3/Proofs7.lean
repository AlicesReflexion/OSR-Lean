module

public import OSR.Rubi.C3.S3_2_3.Stated
public import OSR.Rubi.C3.S3_2_3.Stated3
public import OSR.Rubi.C3.S3_2_3.Stated4
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.LogarithmRatios
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.3: logarithms of products of powers -/

namespace OSR.Rubi.S3_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.2.3 #3, off the branch cuts. -/
theorem rule3_logProductOverLinear_v2fractional_complex : rule3_logProductOverLinear.HoldsFX rule3_logProductOverLinear.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule3_logProductOverLinear.heads])
    (fun E _ => cutThin_of_varies fun env hcs t hF e he => by
      have K := PowerCalc.complexWith E
      simp [rule3_logProductOverLinear, CondF, DefinedF, evalF, K.pow_neg_one] at hcs hF
      rcases List.mem_cons.1 he with rfl | he
      · simp [rule3_logProductOverLinear, evalF, DefinedF]
        exact ((Varies.var t).const_mul hcs.2.2.2.2.2.2).const_add _
      obtain rfl := List.mem_singleton.1 he
      simp [rule3_logProductOverLinear, evalF, DefinedF]
      exact ⟨hF.1.1, varies_product hcs.1 hcs.2.1 hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.2.1 ((((hF.1.1.1.1.and hF.1.1.1.2).and hF.1.1.2).and hF.1.2).mono fun _ h => h)⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := LogCalc.offLog E
    simp [rule3_logProductOverLinear, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h', env "p" = p, env "q" = q, env "r" = r at *
    obtain ⟨h0, hb, hd, hp, hq, hr, hg⟩ := hcs
    replace hD := hD.mono fun v h => (show (offLog E).lnDefined _ ∧ _ from h)
    have h := (hF.and hD).self_of_nhds
    have hu := K.ne_zero _ _ h.1.1.1.1.1
    have hv := K.ne_zero _ _ h.1.1.1.1.2
    have hM := deriv_ln_product K L h.1.1.1.1.1 h.1.1.1.1.2 h.1.1.1.2 h.1.1.2
    have hf := ne_zero_of_or K h.1.2
    have hl := L.ln _ h.2.1
    refine ⟨⟨(hF.and hD).mono fun v h => ⟨h.2.1, .inl (K.ne_zero _ _ h.1.1.1.1.1)⟩, (hF.and hD).mono fun v h => ⟨h.2.1, .inl (K.ne_zero _ _ h.1.1.1.1.2)⟩⟩,
      fun Φ h₁ h₂ => ⟨(hF.and hD).mono fun v h => ⟨⟨h.2.1, h.1.1⟩, .inl hg⟩, ?_⟩⟩
    exact hasDerivAt_form (deriv_ln_linear_parts (α := -(b * p * r)) (β := -(d * q * r)) hg hf hl
      (hM.congr_deriv (by ring)) h₁ h₂) (fun v => by ring) rfl

/-- RUBI 3.2.3 #3, with `ln |·|` over ℝ. -/
theorem rule3_logProductOverLinear_real_form_v2fractional_real : rule3_logProductOverLinear_real_form.HoldsFX rule3_logProductOverLinear_real_form.heads .real :=
  ⟨by simp [Supported, rule3_logProductOverLinear_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule3_logProductOverLinear_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h', env "p" = p, env "q" = q, env "r" = r at *
    have hg := hcs
    have h := hF.self_of_nhds
    have hu := K.ne_zero _ _ h.1.1.1.1
    have hv := K.ne_zero _ _ h.1.1.1.2
    have hM := deriv_ln_product K L h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2
    have hf := ne_zero_of_or K h.2
    have hl := Real.hasDerivAt_log hf
    refine ⟨⟨hF.mono fun v h => ⟨ne_zero_of_or K h.2, .inl (K.ne_zero _ _ h.1.1.1.1)⟩, hF.mono fun v h => ⟨ne_zero_of_or K h.2, .inl (K.ne_zero _ _ h.1.1.1.2)⟩⟩,
      fun Φ h₁ h₂ => ⟨hF.mono fun v h => ⟨⟨ne_zero_of_or K h.2, h.1⟩, .inl hg⟩, ?_⟩⟩
    exact hasDerivAt_form (deriv_ln_linear_parts (α := -(b * p * r)) (β := -(d * q * r)) hg hf hl
      (hM.congr_deriv (by ring)) h₁ h₂) (fun v => by ring) rfl⟩

/-- Rubi 4.17.3.0, 3.2.3 #3, off the branch cuts. -/
theorem rule3_v2fractional_complex : rule3.HoldsFX rule3.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule3.heads])
    (fun E _ => cutThin_of_varies fun env hcs t hF e he => by
      have K := PowerCalc.complexWith E
      simp [rule3, CondF, DefinedF, evalF, K.pow_neg_one] at hcs hF
      rcases List.mem_cons.1 he with rfl | he
      · simp [rule3, evalF, DefinedF]
        exact ((Varies.var t).const_mul hcs.2.2.2.2.2.2).const_add _
      obtain rfl := List.mem_singleton.1 he
      simp [rule3, evalF, DefinedF]
      exact ⟨hF.1.1, varies_product hcs.1 hcs.2.1 hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.2.1 ((((hF.1.1.1.1.and hF.1.1.1.2).and hF.1.1.2).and hF.1.2).mono fun _ h => h)⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := LogCalc.offLog E
    simp [rule3, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h', env "p" = p, env "q" = q, env "r" = r at *
    obtain ⟨h0, hb, hd, hp, hq, hr, hg⟩ := hcs
    replace hD := hD.mono fun v h => (show (offLog E).lnDefined _ ∧ _ from h)
    have h := (hF.and hD).self_of_nhds
    have hu := K.ne_zero _ _ h.1.1.1.1.1
    have hv := K.ne_zero _ _ h.1.1.1.1.2
    have hM := deriv_ln_product K L h.1.1.1.1.1 h.1.1.1.1.2 h.1.1.1.2 h.1.1.2
    have hf := ne_zero_of_or K h.1.2
    have hl := L.ln _ h.2.1
    refine ⟨⟨(hF.and hD).mono fun v h => ⟨h.2.1, .inl (K.ne_zero _ _ h.1.1.1.1.1)⟩, (hF.and hD).mono fun v h => ⟨h.2.1, .inl (K.ne_zero _ _ h.1.1.1.1.2)⟩⟩,
      fun Φ h₁ h₂ => ⟨(hF.and hD).mono fun v h => ⟨⟨h.2.1, h.1.1⟩, .inl hg⟩, ?_⟩⟩
    exact hasDerivAt_form (deriv_ln_linear_parts (α := -(b * p * r)) (β := -(d * q * r)) hg hf hl
      (hM.congr_deriv (by ring)) h₁ h₂) (fun v => by ring) rfl

/-- Rubi 4.17.3.0, 3.2.3 #3, with `ln |·|` over ℝ. -/
theorem rule3_real_form_v2fractional_real : rule3_real_form.HoldsFX rule3_real_form.heads .real :=
  ⟨by simp [Supported, rule3_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule3_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h', env "p" = p, env "q" = q, env "r" = r at *
    have hg := hcs
    have h := hF.self_of_nhds
    have hu := K.ne_zero _ _ h.1.1.1.1
    have hv := K.ne_zero _ _ h.1.1.1.2
    have hM := deriv_ln_product K L h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2
    have hf := ne_zero_of_or K h.2
    have hl := Real.hasDerivAt_log hf
    refine ⟨⟨hF.mono fun v h => ⟨ne_zero_of_or K h.2, .inl (K.ne_zero _ _ h.1.1.1.1)⟩, hF.mono fun v h => ⟨ne_zero_of_or K h.2, .inl (K.ne_zero _ _ h.1.1.1.2)⟩⟩,
      fun Φ h₁ h₂ => ⟨hF.mono fun v h => ⟨⟨ne_zero_of_or K h.2, h.1⟩, .inl hg⟩, ?_⟩⟩
    exact hasDerivAt_form (deriv_ln_linear_parts (α := -(b * p * r)) (β := -(d * q * r)) hg hf hl
      (hM.congr_deriv (by ring)) h₁ h₂) (fun v => by ring) rfl⟩

/-- RUBI 3.2.3 #6, off the branch cuts. -/
theorem rule7_logSquareProductOverLinear_v2fractional_complex : rule7_logSquareProductOverLinear.HoldsFX rule7_logSquareProductOverLinear.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule7_logSquareProductOverLinear.heads])
    (fun E _ => cutThin_of_varies fun env hcs t hF e he => by
      have K := PowerCalc.complexWith E
      simp [rule7_logSquareProductOverLinear, CondF, DefinedF, evalF, K.pow_neg_one] at hcs hF
      rcases List.mem_cons.1 he with rfl | he
      · simp [rule7_logSquareProductOverLinear, evalF, DefinedF]
        exact ((Varies.var t).const_mul hcs.2.2.2.2.2.2).const_add _
      obtain rfl := List.mem_singleton.1 he
      simp [rule7_logSquareProductOverLinear, evalF, DefinedF]
      exact ⟨hF.1.1, varies_product hcs.1 hcs.2.1 hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.2.1 ((((hF.1.1.1.1.and hF.1.1.1.2).and hF.1.1.2).and hF.1.2).mono fun _ h => h)⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := LogCalc.offLog E
    simp [rule7_logSquareProductOverLinear, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h', env "p" = p, env "q" = q, env "r" = r at *
    obtain ⟨h0, hb, hd, hp, hq, hr, hg⟩ := hcs
    replace hD := hD.mono fun v h => (show (offLog E).lnDefined _ ∧ _ from h)
    have h := (hF.and hD).self_of_nhds
    have hu := K.ne_zero _ _ h.1.1.1.1.1
    have hv := K.ne_zero _ _ h.1.1.1.1.2
    have hM := deriv_ln_product K L h.1.1.1.1.1 h.1.1.1.1.2 h.1.1.1.2 h.1.1.2
    have hf := ne_zero_of_or K h.1.2
    have hl := L.ln _ h.2.1
    refine ⟨⟨(hF.and hD).mono fun v h => ⟨⟨h.2.1, h.1.1⟩, .inl (K.ne_zero _ _ h.1.1.1.1.1)⟩, (hF.and hD).mono fun v h => ⟨⟨h.2.1, h.1.1⟩, .inl (K.ne_zero _ _ h.1.1.1.1.2)⟩⟩,
      fun Φ h₁ h₂ => ⟨(hF.and hD).mono fun v h => ⟨⟨h.2.1, h.1.1⟩, .inl hg⟩, ?_⟩⟩
    have sq : ∀ u, (offLogPower E).pow u 2 = u ^ 2 := fun u => by simpa using K.pow_int u 2
    simp only [sq]
    refine hasDerivAt_form (deriv_ln_linear_parts (α := -(2 * b * p * r)) (β := -(2 * d * q * r)) hg hf hl
      ((hM.fun_pow 2).congr_deriv ?_) (h₁.congr_deriv (mul_assoc _ _ _)) (h₂.congr_deriv (mul_assoc _ _ _)))
      (fun v => by ring) rfl
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring

/-- RUBI 3.2.3 #6, with `ln |·|` over ℝ. -/
theorem rule7_logSquareProductOverLinear_real_form_v2fractional_real : rule7_logSquareProductOverLinear_real_form.HoldsFX rule7_logSquareProductOverLinear_real_form.heads .real :=
  ⟨by simp [Supported, rule7_logSquareProductOverLinear_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule7_logSquareProductOverLinear_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h', env "p" = p, env "q" = q, env "r" = r at *
    have hg := hcs
    have h := hF.self_of_nhds
    have hu := K.ne_zero _ _ h.1.1.1.1
    have hv := K.ne_zero _ _ h.1.1.1.2
    have hM := deriv_ln_product K L h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2
    have hf := ne_zero_of_or K h.2
    have hl := Real.hasDerivAt_log hf
    refine ⟨⟨hF.mono fun v h => ⟨⟨ne_zero_of_or K h.2, h.1⟩, .inl (K.ne_zero _ _ h.1.1.1.1)⟩, hF.mono fun v h => ⟨⟨ne_zero_of_or K h.2, h.1⟩, .inl (K.ne_zero _ _ h.1.1.1.2)⟩⟩,
      fun Φ h₁ h₂ => ⟨hF.mono fun v h => ⟨⟨ne_zero_of_or K h.2, h.1⟩, .inl hg⟩, ?_⟩⟩
    have sq : ∀ u, (PowerExt.realWith E).pow u 2 = u ^ 2 := fun u => by simpa using K.pow_int u 2
    simp only [sq]
    refine hasDerivAt_form (deriv_ln_linear_parts (α := -(2 * b * p * r)) (β := -(2 * d * q * r)) hg hf hl
      ((hM.fun_pow 2).congr_deriv ?_) (h₁.congr_deriv (mul_assoc _ _ _)) (h₂.congr_deriv (mul_assoc _ _ _)))
      (fun v => by ring) rfl
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring⟩

/-- Rubi 4.17.3.0, 3.2.3 #7, off the branch cuts. -/
theorem rule7_v2fractional_complex : rule7.HoldsFX rule7.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule7.heads])
    (fun E _ => cutThin_of_varies fun env hcs t hF e he => by
      have K := PowerCalc.complexWith E
      simp [rule7, CondF, DefinedF, evalF, K.pow_neg_one] at hcs hF
      rcases List.mem_cons.1 he with rfl | he
      · simp [rule7, evalF, DefinedF]
        exact ((Varies.var t).const_mul hcs.2.2.2.2.2.2).const_add _
      obtain rfl := List.mem_singleton.1 he
      simp [rule7, evalF, DefinedF]
      exact ⟨hF.1.1, varies_product hcs.1 hcs.2.1 hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.2.1 ((((hF.1.1.1.1.and hF.1.1.1.2).and hF.1.1.2).and hF.1.2).mono fun _ h => h)⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := LogCalc.offLog E
    simp [rule7, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h', env "p" = p, env "q" = q, env "r" = r at *
    obtain ⟨h0, hb, hd, hp, hq, hr, hg⟩ := hcs
    replace hD := hD.mono fun v h => (show (offLog E).lnDefined _ ∧ _ from h)
    have h := (hF.and hD).self_of_nhds
    have hu := K.ne_zero _ _ h.1.1.1.1.1
    have hv := K.ne_zero _ _ h.1.1.1.1.2
    have hM := deriv_ln_product K L h.1.1.1.1.1 h.1.1.1.1.2 h.1.1.1.2 h.1.1.2
    have hf := ne_zero_of_or K h.1.2
    have hl := L.ln _ h.2.1
    refine ⟨⟨(hF.and hD).mono fun v h => ⟨⟨h.2.1, h.1.1⟩, .inl (K.ne_zero _ _ h.1.1.1.1.1)⟩, (hF.and hD).mono fun v h => ⟨⟨h.2.1, h.1.1⟩, .inl (K.ne_zero _ _ h.1.1.1.1.2)⟩⟩,
      fun Φ h₁ h₂ => ⟨(hF.and hD).mono fun v h => ⟨⟨h.2.1, h.1.1⟩, .inl hg⟩, ?_⟩⟩
    have sq : ∀ u, (offLogPower E).pow u 2 = u ^ 2 := fun u => by simpa using K.pow_int u 2
    simp only [sq]
    refine hasDerivAt_form (deriv_ln_linear_parts (α := -(2 * b * p * r)) (β := -(2 * d * q * r)) hg hf hl
      ((hM.fun_pow 2).congr_deriv ?_) (h₁.congr_deriv (mul_assoc _ _ _)) (h₂.congr_deriv (mul_assoc _ _ _)))
      (fun v => by ring) rfl
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring

/-- Rubi 4.17.3.0, 3.2.3 #7, with `ln |·|` over ℝ. -/
theorem rule7_real_form_v2fractional_real : rule7_real_form.HoldsFX rule7_real_form.heads .real :=
  ⟨by simp [Supported, rule7_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule7_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h', env "p" = p, env "q" = q, env "r" = r at *
    have hg := hcs
    have h := hF.self_of_nhds
    have hu := K.ne_zero _ _ h.1.1.1.1
    have hv := K.ne_zero _ _ h.1.1.1.2
    have hM := deriv_ln_product K L h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2
    have hf := ne_zero_of_or K h.2
    have hl := Real.hasDerivAt_log hf
    refine ⟨⟨hF.mono fun v h => ⟨⟨ne_zero_of_or K h.2, h.1⟩, .inl (K.ne_zero _ _ h.1.1.1.1)⟩, hF.mono fun v h => ⟨⟨ne_zero_of_or K h.2, h.1⟩, .inl (K.ne_zero _ _ h.1.1.1.2)⟩⟩,
      fun Φ h₁ h₂ => ⟨hF.mono fun v h => ⟨⟨ne_zero_of_or K h.2, h.1⟩, .inl hg⟩, ?_⟩⟩
    have sq : ∀ u, (PowerExt.realWith E).pow u 2 = u ^ 2 := fun u => by simpa using K.pow_int u 2
    simp only [sq]
    refine hasDerivAt_form (deriv_ln_linear_parts (α := -(2 * b * p * r)) (β := -(2 * d * q * r)) hg hf hl
      ((hM.fun_pow 2).congr_deriv ?_) (h₁.congr_deriv (mul_assoc _ _ _)) (h₂.congr_deriv (mul_assoc _ _ _)))
      (fun v => by ring) rfl
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring⟩

/-- RUBI 3.2.3 #5, off the branch cuts. -/
theorem rule5_v2fractional_complex : rule5.HoldsFX rule5.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule5.heads])
    (fun E _ => cutThin_cons (cutThin_cons (cutThin_of_varies fun env hcs t hF e he => by
      have K := PowerCalc.complexWith E
      simp [rule5, CondF, DefinedF, evalF, K.pow_neg_one] at hcs hF
      rcases List.mem_cons.1 he with rfl | he
      · simp [rule5, evalF, DefinedF]
        exact ((Varies.var t).const_mul hcs.2.1).const_add _
      rcases List.mem_cons.1 he with rfl | he
      · simp [rule5, evalF, DefinedF]
        exact ((Varies.var t).const_mul hcs.2.2.1).const_add _
      obtain rfl := List.mem_singleton.1 he
      simp [rule5, evalF, DefinedF]
      exact ⟨hF.1.1, varies_product hcs.1 hcs.2.1 hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.2 ((((hF.1.1.1.1.and hF.1.1.1.2).and hF.1.1.2).and hF.1.2).mono fun _ h => h)⟩
    ) (cutThin_of_varies fun env hcs t hF e he => by
      have K := PowerCalc.complexWith E
      obtain rfl := List.mem_singleton.1 he
      have hs := hF.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2 (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (by simp)
      simp [rule5, CondF, DefinedF, evalF, -eventually_and] at hcs hs ⊢
      have hd : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined (env "c" + env "d" * v) (env "q" * env "r") :=
        hs.mono fun v h => .inl h
      exact ⟨hd, (((Varies.var t).const_mul hcs.2.2.1).const_add _).power (mul_ne_zero hcs.2.2.2.2.1 hcs.2.2.2.2.2) hd⟩)) (cutThin_of_varies fun env hcs t hF e he => by
      have K := PowerCalc.complexWith E
      obtain rfl := List.mem_singleton.1 he
      have hs := hF.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2 (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (by simp)
      simp [rule5, CondF, DefinedF, evalF, -eventually_and] at hcs hs ⊢
      have hd : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined (env "a" + env "b" * v) (env "p" * env "r") :=
        hs.mono fun v h => .inl h
      exact ⟨hd, (((Varies.var t).const_mul hcs.2.1).const_add _).power (mul_ne_zero hcs.2.2.2.1 hcs.2.2.2.2.2) hd⟩)) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := LogCalc.offLog E
    simp [rule5, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h', env "p" = p, env "q" = q, env "r" = r at *
    obtain ⟨h0, hb, hd, hp, hq, hr⟩ := hcs
    replace hD := hD.mono fun v h => (show (offLog E).lnDefined _ ∧ (offLog E).lnDefined _ ∧ _ from h)
    have h := (hF.and hD).self_of_nhds
    have hu := K.ne_zero _ _ h.1.1.1.1.1
    have hv := K.ne_zero _ _ h.1.1.1.1.2
    have hM := deriv_ln_product K L h.1.1.1.1.1 h.1.1.1.1.2 h.1.1.1.2 h.1.1.2
    have hA := deriv_ln_of_logDeriv L (logDeriv_pow K (logDeriv_linear hu) (p := p * r) (.inl h.2.2.2.1)) h.2.1
    have hB := deriv_ln_of_logDeriv L (logDeriv_pow K (logDeriv_linear hv) (p := q * r) (.inl h.2.2.2.2.1)) h.2.2.1
    refine ⟨⟨(hF.and hD).mono fun v h => ⟨⟨⟨.inl h.2.2.2.1, h.2.1⟩, ⟨.inl h.2.2.2.2.1, h.2.2.1⟩⟩, h.1.2⟩,
      (hF.and hD).mono fun v h => ⟨⟨.inl h.2.2.2.2.1, h.2.2.1⟩, h.1.2⟩,
      (hF.and hD).mono fun v h => ⟨⟨⟨⟨.inl h.2.2.2.1, h.2.1⟩, ⟨.inl h.2.2.2.2.1, h.2.2.1⟩⟩, h.1.1⟩, h.1.2⟩⟩,
      fun Φ h₁ h₂ h₃ => ⟨(hF.and hD).mono fun v h => ⟨⟨h.1.1, ⟨.inl h.2.2.2.1, h.2.1⟩⟩, ⟨.inl h.2.2.2.2.1, h.2.2.1⟩⟩,
        (h₁.fun_add (((hM.fun_add hA.fun_neg).fun_add hB.fun_neg).fun_mul ((h₂.const_mul 2).fun_add h₃))).congr_deriv ?_⟩⟩
    have sq : ∀ u, (offLogPower E).pow u 2 = u ^ 2 := fun u => by simpa using K.pow_int u 2
    simp only [sq]
    ring

/-- RUBI 3.2.3 #5, with `ln |·|` over ℝ. -/
theorem rule5_real_form_v2fractional_real : rule5_real_form.HoldsFX rule5_real_form.heads .real :=
  ⟨by simp [Supported, rule5_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule5_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h', env "p" = p, env "q" = q, env "r" = r at *
    have h := hF.self_of_nhds
    have hu := K.ne_zero _ _ h.1.1.1.1
    have hv := K.ne_zero _ _ h.1.1.1.2
    have hM := deriv_ln_product K L h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2
    have hA : HasDerivAt (fun v => Real.log (a + b * v)) (b * (a + b * t)⁻¹) t := ((logDeriv_linear hu).log hu).congr_deriv (mul_div_cancel_left₀ _ hu)
    have hB : HasDerivAt (fun v => Real.log (c + d * v)) (d * (c + d * t)⁻¹) t := ((logDeriv_linear hv).log hv).congr_deriv (mul_div_cancel_left₀ _ hv)
    refine ⟨⟨hF.mono fun v h => ⟨⟨(K.ne_zero _ _ h.1.1.1.1), (K.ne_zero _ _ h.1.1.1.2)⟩, h.2⟩,
      hF.mono fun v h => ⟨(K.ne_zero _ _ h.1.1.1.2), h.2⟩,
      hF.mono fun v h => ⟨⟨⟨(K.ne_zero _ _ h.1.1.1.1), (K.ne_zero _ _ h.1.1.1.2)⟩, h.1⟩, h.2⟩⟩,
      fun Φ h₁ h₂ h₃ => ⟨hF.mono fun v h => ⟨⟨h.1, (K.ne_zero _ _ h.1.1.1.1)⟩, (K.ne_zero _ _ h.1.1.1.2)⟩,
        (h₁.fun_add (((hM.fun_add (hA.const_mul (p * r)).fun_neg).fun_add (hB.const_mul (q * r)).fun_neg).fun_mul ((h₂.const_mul 2).fun_add h₃))).congr_deriv ?_⟩⟩
    have sq : ∀ u, (PowerExt.realWith E).pow u 2 = u ^ 2 := fun u => by simpa using K.pow_int u 2
    simp only [sq]
    ring⟩

/-- RUBI 3.2.3 #9, off the branch cuts. -/
theorem rule10_v2fractional_complex : rule10.HoldsFX rule10.heads .complex := by
  refine ⟨by simp [Supported, rule10.heads], fun E _ => ⟨cutThin_cons (cutThin_cons (cutThin_of_varies fun env hcs t hF e he => by
      have K := PowerCalc.complexWith E
      simp [rule10, CondF, DefinedF, evalF, K.pow_neg_one] at hcs hF
      rcases List.mem_cons.1 he with rfl | he
      · simp [rule10, evalF, DefinedF]
        exact ((Varies.var t).const_mul hcs.2.1).const_add _
      rcases List.mem_cons.1 he with rfl | he
      · simp [rule10, evalF, DefinedF]
        exact ((Varies.var t).const_mul hcs.2.2.1).const_add _
      obtain rfl := List.mem_singleton.1 he
      simp [rule10, evalF, DefinedF]
      exact ⟨hF.1.2.1, varies_product hcs.1 hcs.2.1 hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.2 ((((hF.1.2.1.1.1.and hF.1.2.1.1.2).and hF.1.2.1.2).and hF.1.2.2).mono fun _ h => h)⟩
    ) (cutThin_of_varies fun env hcs t hF e he => by
      have K := PowerCalc.complexWith E
      obtain rfl := List.mem_singleton.1 he
      have hs := hF.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2 (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (by simp)
      simp [rule10, CondF, DefinedF, evalF, -eventually_and] at hcs hs ⊢
      have hd : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined (env "c" + env "d" * v) (env "q" * env "r") :=
        hs.mono fun v h => .inl h
      exact ⟨hd, (((Varies.var t).const_mul hcs.2.2.1).const_add _).power (mul_ne_zero hcs.2.2.2.2.1 hcs.2.2.2.2.2) hd⟩)) (cutThin_of_varies fun env hcs t hF e he => by
      have K := PowerCalc.complexWith E
      obtain rfl := List.mem_singleton.1 he
      have hs := hF.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2 (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (by simp)
      simp [rule10, CondF, DefinedF, evalF, -eventually_and] at hcs hs ⊢
      have hd : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined (env "a" + env "b" * v) (env "p" * env "r") :=
        hs.mono fun v h => .inl h
      exact ⟨hd, (((Varies.var t).const_mul hcs.2.1).const_add _).power (mul_ne_zero hcs.2.2.2.1 hcs.2.2.2.2.2) hd⟩), ?_⟩⟩
  simp only [CRule.HoldsShapeF, CRule.offCut, CRule.HoldsShapeOfF, show rule10.shape = .antiderivRec from rfl]
  intro env hcs t hF
  replace hF := hF.mono fun v hv => (definedF_cutAway_complex rule10.body rule10.offCutComplex).1 hv
  simp only [evalF_cutAway]
  have K := PowerCalc.complexWith E
  simp [rule10, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hF ⊢
  have h := hF.self_of_nhds
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
    env "h" = h', env "i" = i, env "j" = j, env "k" = k, env "n" = n, env "p" = p, env "q" = q,
    env "r" = r, env "s" = s, env "t" = t' at *
  have K' := (Laws.offLog E).pow
  have L := LogCalc.offLog E
  have hM : HasDerivAt (fun x => (Interp.complex.withExt E).ln (e * (PowerExt.complexWith E).pow (f *
      (PowerExt.complexWith E).pow (a + b * x) p * (PowerExt.complexWith E).pow (c + d * x) q) r)) _ t :=
    deriv_ln_product K' L h.1.1.2.1.1.1 h.1.1.2.1.1.2 h.1.1.2.1.2 h.2.2.2.2.2.2
  have hA : HasDerivAt (fun x => (Interp.complex.withExt E).ln ((PowerExt.complexWith E).pow (a + b * x) (p * r))) _ t :=
    deriv_ln_of_logDeriv L (logDeriv_pow K' (logDeriv_linear (K.ne_zero _ _ h.1.1.2.1.1.1)) h.2.1.1) h.2.1.2
  have hB : HasDerivAt (fun x => (Interp.complex.withExt E).ln ((PowerExt.complexWith E).pow (c + d * x) (q * r))) _ t :=
    deriv_ln_of_logDeriv L (logDeriv_pow K' (logDeriv_linear (K.ne_zero _ _ h.1.1.2.1.1.2)) h.2.2.1.1) h.2.2.1.2
  have nz : ∀ z : ℂ, z ∈ Complex.slitPlane → (Interp.complex.withExt E).lnDefined z :=
    fun _ => Complex.slitPlane_ne_zero
  refine ⟨⟨hF.mono fun v h => ⟨h.1.1.1, h.1.2⟩,
    hF.mono fun v h => ⟨⟨⟨h.2.1.1, nz _ h.2.1.2⟩, h.1.1.1⟩, h.1.2⟩,
    hF.mono fun v h => ⟨⟨⟨h.2.2.1.1, nz _ h.2.2.1.2⟩, h.1.1.1⟩, h.1.2⟩⟩,
    fun Φ h₁ h₂ h₃ => ⟨hF.mono fun v h => ⟨⟨h.1.1.2, h.2.1.1, nz _ h.2.1.2⟩, h.2.2.1.1, nz _ h.2.2.1.2⟩,
      (((((hM.fun_add hA.fun_neg).fun_add hB.fun_neg).fun_mul h₁).fun_add h₂).fun_add h₃).congr_deriv ?_⟩⟩
  ring


/-- RUBI 3.2.3 #9, with `ln |·|` over ℝ. -/
theorem rule10_real_form_v2fractional_real : rule10_real_form.HoldsFX rule10_real_form.heads .real :=
  ⟨by simp [Supported, rule10_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule10_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h', env "i" = i, env "j" = j, env "k" = k, env "n" = n, env "p" = p, env "q" = q, env "r" = r, env "s" = s, env "t" = t' at *
    have h := hF.self_of_nhds
    have hu := K.ne_zero _ _ h.1.2.1.1.1
    have hv := K.ne_zero _ _ h.1.2.1.1.2
    have hM := deriv_ln_product K L h.1.2.1.1.1 h.1.2.1.1.2 h.1.2.1.2 h.1.2.2
    have hA : HasDerivAt (fun v => Real.log (a + b * v)) (b * (a + b * t)⁻¹) t := ((logDeriv_linear hu).log hu).congr_deriv (mul_div_cancel_left₀ _ hu)
    have hB : HasDerivAt (fun v => Real.log (c + d * v)) (d * (c + d * t)⁻¹) t := ((logDeriv_linear hv).log hv).congr_deriv (mul_div_cancel_left₀ _ hv)
    refine ⟨⟨hF.mono fun v h => ⟨h.1.1, h.2⟩,
      hF.mono fun v h => ⟨⟨(K.ne_zero _ _ h.1.2.1.1.1), h.1.1⟩, h.2⟩,
      hF.mono fun v h => ⟨⟨(K.ne_zero _ _ h.1.2.1.1.2), h.1.1⟩, h.2⟩⟩,
      fun Φ h₁ h₂ h₃ => ⟨hF.mono fun v h => ⟨⟨h.1.2, (K.ne_zero _ _ h.1.2.1.1.1)⟩, (K.ne_zero _ _ h.1.2.1.1.2)⟩,
        (((((hM.fun_add (hA.const_mul (p * r)).fun_neg).fun_add (hB.const_mul (q * r)).fun_neg).fun_mul h₁).fun_add h₂).fun_add h₃).congr_deriv ?_⟩⟩
    ring⟩

/-- RUBI 3.2.3 #13, off the branch cuts. -/
theorem rule17_v2fractional_complex : rule17.HoldsFX rule17.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule17.heads])
    (fun E _ => cutThin_of_varies fun env hcs t hF e he => by
      have K := PowerCalc.complexWith E
      simp [rule17, CondF, DefinedF, evalF, K.pow_neg_one] at hcs hF
      rcases List.mem_cons.1 he with rfl | he
      · simp [rule17, evalF, DefinedF]
        exact ((Varies.var t).const_mul hcs.2.1).const_add _
      rcases List.mem_cons.1 he with rfl | he
      · simp [rule17, evalF, DefinedF]
        exact ((Varies.var t).const_mul hcs.2.2.1).const_add _
      obtain rfl := List.mem_singleton.1 he
      simp [rule17, evalF, DefinedF]
      exact ⟨hF.2.1, varies_product hcs.1 hcs.2.1 hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.2 ((((hF.2.1.1.1.and hF.2.1.1.2).and hF.2.1.2).and hF.2.2).mono fun _ h => h)⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := LogCalc.offLog E
    simp [rule17, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "p" = p, env "q" = q, env "r" = r at *
    obtain ⟨h0, hb, hd, hp, hq, hr⟩ := hcs
    replace hD := hD.mono fun v h => (show (offLog E).lnDefined _ ∧ (offLog E).lnDefined _ ∧ _ from h)
    have h := (hF.and hD).self_of_nhds
    have hu := K.ne_zero _ _ h.1.2.1.1.1
    have hv := K.ne_zero _ _ h.1.2.1.1.2
    have hM := deriv_ln_product K L h.1.2.1.1.1 h.1.2.1.1.2 h.1.2.1.2 h.1.2.2
    have hA := deriv_ln_of_logDeriv L (logDeriv_linear hu) h.2.1
    have hB := deriv_ln_of_logDeriv L (logDeriv_linear hv) h.2.2.1
    refine ⟨⟨(hF.and hD).mono fun v h => ⟨h.1.1, h.2.1⟩,
      (hF.and hD).mono fun v h => ⟨h.1.1, h.2.2.1⟩,
      (hF.and hD).mono fun v h => h.1.1⟩,
      fun Φ h₁ h₂ h₃ => ⟨(hF.and hD).mono fun v h => ⟨⟨h.2.1, h.2.2.1⟩, h.1.2⟩,
        (((h₁.const_mul (p * r)).fun_add (h₂.const_mul (q * r))).fun_add ((hM.fun_add ((hB.const_mul (q * r)).fun_neg.fun_add (hA.const_mul (p * r)).fun_neg)).fun_mul h₃)).congr_deriv ?_⟩⟩
    ring

/-- RUBI 3.2.3 #13, with `ln |·|` over ℝ. -/
theorem rule17_real_form_v2fractional_real : rule17_real_form.HoldsFX rule17_real_form.heads .real :=
  ⟨by simp [Supported, rule17_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule17_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "p" = p, env "q" = q, env "r" = r at *
    have h := hF.self_of_nhds
    have hu := K.ne_zero _ _ h.2.1.1.1
    have hv := K.ne_zero _ _ h.2.1.1.2
    have hM := deriv_ln_product K L h.2.1.1.1 h.2.1.1.2 h.2.1.2 h.2.2
    have hA : HasDerivAt (fun v => Real.log (a + b * v)) (b * (a + b * t)⁻¹) t := ((logDeriv_linear hu).log hu).congr_deriv (mul_div_cancel_left₀ _ hu)
    have hB : HasDerivAt (fun v => Real.log (c + d * v)) (d * (c + d * t)⁻¹) t := ((logDeriv_linear hv).log hv).congr_deriv (mul_div_cancel_left₀ _ hv)
    refine ⟨⟨hF.mono fun v h => ⟨h.1, (K.ne_zero _ _ h.2.1.1.1)⟩,
      hF.mono fun v h => ⟨h.1, (K.ne_zero _ _ h.2.1.1.2)⟩,
      hF.mono fun v h => h.1⟩,
      fun Φ h₁ h₂ h₃ => ⟨hF.mono fun v h => ⟨⟨(K.ne_zero _ _ h.2.1.1.1), (K.ne_zero _ _ h.2.1.1.2)⟩, h.2⟩,
        (((h₁.const_mul (p * r)).fun_add (h₂.const_mul (q * r))).fun_add ((hM.fun_add ((hB.const_mul (q * r)).fun_neg.fun_add (hA.const_mul (p * r)).fun_neg)).fun_mul h₃)).congr_deriv ?_⟩⟩
    ring⟩

end OSR.Rubi.S3_2_3
