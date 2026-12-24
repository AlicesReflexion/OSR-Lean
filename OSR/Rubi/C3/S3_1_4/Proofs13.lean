module

public import OSR.Rubi.C3.S3_1_4.Stated
public import OSR.Rubi.C3.S3_1_4.Stated4
public import OSR.Rubi.C3.S3_1_4.StatedConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LogarithmParts
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: integration by parts with a logarithm, and a locally constant factor -/

namespace OSR.Rubi.S3_1_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Rubi 4.17.3.0, 3.1.4 #6, off the branch cuts. -/
theorem rule6_v2fractional_complex :
    rule6.HoldsFX rule6.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule6.heads])
    (fun E _ => cutThin_add (by decide) fun env hcs t hF => by
      have K := PowerCalc.complexWith E
      simp [rule6, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
      obtain ⟨-, -, -, -, h1, h2, h3⟩ := hcs
      have hp := hF.mono fun v h => h.2.1
      exact ⟨hp.mono fun v h => ⟨h, .inl h1⟩, varies_one_add_pow h1 h2 h3 hp⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have M := (Laws.offLog E).alg
    have L := LogCalc.offLog E
    simp [rule6, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r, env "f" = f, env "m" = m at *
    obtain ⟨rfl, hfm, hc, hn, hd, he, hr⟩ := hcs
    have hfm : (∃ k : ℤ, r + -1 = k) ∨ _ := hfm.imp_left fun ⟨k, h⟩ => ⟨k, (Interp.complex.toInt?_eq _ _).1 h⟩
    have hpow : ∀ v, _ → _ → _ := fun v h h' => M.mul_base f v (r + -1) hfm h
      (by simpa using K.shift_defined v r (-1) h')
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨⟨⟨h.1.2.1, .inl hd⟩, h.2.1⟩, h.1.1.2.1, ?_⟩,
      .inl (K.ne_zero _ _ h.1.2.1)⟩, fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ?_, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.1.2.2
    · have h1 := (hpow v h.1.1.1 h.1.2.1).1
      exact ⟨⟨⟨⟨h1, ⟨h.1.2.1, .inl hd⟩, h.2.1⟩, h.1.1.2⟩, .inl ⟨he, hr⟩⟩, h1, .inl ⟨he, hr⟩⟩
    · have h := (hF.and hD).self_of_nhds
      have h0 := ne_zero_of_or K h.1.2.2
      have ht := K.ne_zero _ _ h.1.2.1
      have hY : HasDerivAt (fun v => 1 + e * (offLogPower E).pow v r * d⁻¹) (e * (r * (offLogPower E).pow t r * t⁻¹) * d⁻¹) t :=
        ((((K.hasDerivAt_var h.1.2.1).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have h1 : 1 + e * (offLogPower E).pow t r * d⁻¹ ≠ 0 := L.ln_ne _ h.2.1
      refine hasDerivAt_form (deriv_ln_mul_pow K (A := (offLogPower E).pow f (r + -1) * (e * r)⁻¹)
        (B := -(b * (offLogPower E).pow f (r + -1) * n * p * (e * r)⁻¹)) (L.ln _ (show (offLog E).lnDefined (1 + e * (offLogPower E).pow t r * d⁻¹) from h.2.1)) hY
        (deriv_add_ln_pow K L a b h.1.1.2.1.1 h.1.1.2.1.2) h.1.1.2.2 hΦ (by ring)) (fun v => by ring) ?_
      rw [(hpow t h.1.1.1 h.1.2.1).2, ← sub_eq_add_neg, K.pow_sub_one _ ht]
      generalize (offLogPower E).pow t r = T at *
      field_simp

/-- Rubi 4.17.3.0, 3.1.4 #6, with `ln|·|` over ℝ. -/
theorem rule6_real_form_v2fractional_real :
    rule6_real_form.HoldsFX rule6_real_form.heads .real :=
  ⟨by simp [Supported, rule6_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have M := PowerAlg.realWith E
    have L := LogCalc.realWith E
    simp [rule6_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r, env "f" = f, env "m" = m at *
    obtain ⟨rfl, hfm, hc, hn, hd, he, hr⟩ := hcs
    have hfm : (∃ k : ℤ, r + -1 = k) ∨ _ := hfm.imp_left fun ⟨k, h⟩ => ⟨k, (Interp.real.toInt?_eq _ _).1 h⟩
    have hy : ∀ w : ℝ, d + e * w ≠ 0 → 1 + e * w * d⁻¹ ≠ 0 := fun w h h2 => h (by
      field_simp at h2
      linear_combination h2)
    have hpow : ∀ v, _ → _ → _ := fun v h h' => M.mul_base f v (r + -1) hfm h
      (by simpa using K.shift_defined v r (-1) h')
    refine ⟨hF.mono fun v h => ⟨⟨⟨⟨h.2.1, .inl hd⟩, hy _ (ne_zero_of_or K h.2.2)⟩, h.1.2.1, ?_⟩,
      .inl (K.ne_zero _ _ h.2.1)⟩, fun Φ hΦ => ⟨hF.mono fun v h => ?_, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.2.2
    · have h1 := (hpow v h.1.1 h.2.1).1
      exact ⟨⟨⟨⟨h1, ⟨h.2.1, .inl hd⟩, hy _ (ne_zero_of_or K h.2.2)⟩, h.1.2⟩, .inl ⟨he, hr⟩⟩, h1, .inl ⟨he, hr⟩⟩
    · have h := hF.self_of_nhds
      have h0 := ne_zero_of_or K h.2.2
      have ht := K.ne_zero _ _ h.2.1
      have hY : HasDerivAt (fun v => 1 + e * (PowerExt.realWith E).pow v r * d⁻¹) (e * (r * (PowerExt.realWith E).pow t r * t⁻¹) * d⁻¹) t :=
        ((((K.hasDerivAt_var h.2.1).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have h1 : 1 + e * (PowerExt.realWith E).pow t r * d⁻¹ ≠ 0 := hy _ h0
      refine hasDerivAt_form (deriv_ln_mul_pow K (A := (PowerExt.realWith E).pow f (r + -1) * (e * r)⁻¹)
        (B := -(b * (PowerExt.realWith E).pow f (r + -1) * n * p * (e * r)⁻¹)) (Real.hasDerivAt_log h1) hY
        (deriv_add_ln_pow K L a b h.1.2.1.1 h.1.2.1.2) h.1.2.2 hΦ (by ring)) (fun v => by ring) ?_
      rw [(hpow t h.1.1 h.2.1).2, ← sub_eq_add_neg, K.pow_sub_one _ ht]
      generalize (PowerExt.realWith E).pow t r = T at *
      field_simp⟩

/-- Rubi 4.17.3.0, 3.1.5 #7, off the branch cuts. -/
theorem rule6_releaseRule7Section3_1_5_v2fractional_complex :
    rule6_releaseRule7Section3_1_5.HoldsFX rule6_releaseRule7Section3_1_5.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule6_releaseRule7Section3_1_5.heads])
    (fun E _ => cutThin_add (by decide) fun env hcs t hF => by
      have K := PowerCalc.complexWith E
      simp [rule6_releaseRule7Section3_1_5, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
      obtain ⟨-, -, -, -, h1, h2, h3⟩ := hcs
      have hp := hF.mono fun v h => h.2.1
      exact ⟨hp.mono fun v h => ⟨h, .inl h1⟩, varies_one_add_pow h1 h2 h3 hp⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have M := (Laws.offLog E).alg
    have L := LogCalc.offLog E
    simp [rule6_releaseRule7Section3_1_5, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r, env "f" = f, env "m" = m at *
    obtain ⟨rfl, hfm, hc, hn, hd, he, hr⟩ := hcs
    have hfm : (∃ k : ℤ, r + -1 = k) ∨ _ := hfm.imp_left fun ⟨k, h⟩ => ⟨k, (Interp.complex.toInt?_eq _ _).1 h⟩
    have hpow : ∀ v, _ → _ → _ := fun v h h' => M.mul_base f v (r + -1) hfm h
      (by simpa using K.shift_defined v r (-1) h')
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨⟨⟨h.1.2.1, .inl hd⟩, h.2.1⟩, h.1.1.2.1, ?_⟩,
      .inl (K.ne_zero _ _ h.1.2.1)⟩, fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ?_, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.1.2.2
    · have h1 := (hpow v h.1.1.1 h.1.2.1).1
      exact ⟨⟨⟨⟨h1, ⟨h.1.2.1, .inl hd⟩, h.2.1⟩, h.1.1.2⟩, .inl ⟨he, hr⟩⟩, h1, .inl ⟨he, hr⟩⟩
    · have h := (hF.and hD).self_of_nhds
      have h0 := ne_zero_of_or K h.1.2.2
      have ht := K.ne_zero _ _ h.1.2.1
      have hY : HasDerivAt (fun v => 1 + e * (offLogPower E).pow v r * d⁻¹) (e * (r * (offLogPower E).pow t r * t⁻¹) * d⁻¹) t :=
        ((((K.hasDerivAt_var h.1.2.1).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have h1 : 1 + e * (offLogPower E).pow t r * d⁻¹ ≠ 0 := L.ln_ne _ h.2.1
      refine hasDerivAt_form (deriv_ln_mul_pow K (A := (offLogPower E).pow f (r + -1) * (e * r)⁻¹)
        (B := -(b * (offLogPower E).pow f (r + -1) * n * p * (e * r)⁻¹)) (L.ln _ (show (offLog E).lnDefined (1 + e * (offLogPower E).pow t r * d⁻¹) from h.2.1)) hY
        (deriv_add_ln_pow K L a b h.1.1.2.1.1 h.1.1.2.1.2) h.1.1.2.2 hΦ (by ring)) (fun v => by ring) ?_
      rw [(hpow t h.1.1.1 h.1.2.1).2, ← sub_eq_add_neg, K.pow_sub_one _ ht]
      generalize (offLogPower E).pow t r = T at *
      field_simp

/-- Rubi 4.17.3.0, 3.1.5 #7, with `ln|·|` over ℝ. -/
theorem rule6_releaseRule7Section3_1_5_real_form_v2fractional_real :
    rule6_releaseRule7Section3_1_5_real_form.HoldsFX rule6_releaseRule7Section3_1_5_real_form.heads .real :=
  ⟨by simp [Supported, rule6_releaseRule7Section3_1_5_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have M := PowerAlg.realWith E
    have L := LogCalc.realWith E
    simp [rule6_releaseRule7Section3_1_5_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r, env "f" = f, env "m" = m at *
    obtain ⟨rfl, hfm, hc, hn, hd, he, hr⟩ := hcs
    have hfm : (∃ k : ℤ, r + -1 = k) ∨ _ := hfm.imp_left fun ⟨k, h⟩ => ⟨k, (Interp.real.toInt?_eq _ _).1 h⟩
    have hy : ∀ w : ℝ, d + e * w ≠ 0 → 1 + e * w * d⁻¹ ≠ 0 := fun w h h2 => h (by
      field_simp at h2
      linear_combination h2)
    have hpow : ∀ v, _ → _ → _ := fun v h h' => M.mul_base f v (r + -1) hfm h
      (by simpa using K.shift_defined v r (-1) h')
    refine ⟨hF.mono fun v h => ⟨⟨⟨⟨h.2.1, .inl hd⟩, hy _ (ne_zero_of_or K h.2.2)⟩, h.1.2.1, ?_⟩,
      .inl (K.ne_zero _ _ h.2.1)⟩, fun Φ hΦ => ⟨hF.mono fun v h => ?_, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.2.2
    · have h1 := (hpow v h.1.1 h.2.1).1
      exact ⟨⟨⟨⟨h1, ⟨h.2.1, .inl hd⟩, hy _ (ne_zero_of_or K h.2.2)⟩, h.1.2⟩, .inl ⟨he, hr⟩⟩, h1, .inl ⟨he, hr⟩⟩
    · have h := hF.self_of_nhds
      have h0 := ne_zero_of_or K h.2.2
      have ht := K.ne_zero _ _ h.2.1
      have hY : HasDerivAt (fun v => 1 + e * (PowerExt.realWith E).pow v r * d⁻¹) (e * (r * (PowerExt.realWith E).pow t r * t⁻¹) * d⁻¹) t :=
        ((((K.hasDerivAt_var h.2.1).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have h1 : 1 + e * (PowerExt.realWith E).pow t r * d⁻¹ ≠ 0 := hy _ h0
      refine hasDerivAt_form (deriv_ln_mul_pow K (A := (PowerExt.realWith E).pow f (r + -1) * (e * r)⁻¹)
        (B := -(b * (PowerExt.realWith E).pow f (r + -1) * n * p * (e * r)⁻¹)) (Real.hasDerivAt_log h1) hY
        (deriv_add_ln_pow K L a b h.1.2.1.1 h.1.2.1.2) h.1.2.2 hΦ (by ring)) (fun v => by ring) ?_
      rw [(hpow t h.1.1 h.2.1).2, ← sub_eq_add_neg, K.pow_sub_one _ ht]
      generalize (PowerExt.realWith E).pow t r = T at *
      field_simp⟩

/-- RUBI 3.1.4 #4, off the branch cuts. -/
theorem rule6_listRule4_v2fractional_complex :
    rule6_listRule4.HoldsFX rule6_listRule4.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule6_listRule4.heads])
    (fun E _ => cutThin_add (by decide) fun env hcs t hF => by
      have K := PowerCalc.complexWith E
      simp [rule6_listRule4, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
      obtain ⟨-, -, -, -, h1, h2, h3⟩ := hcs
      have hp := hF.mono fun v h => h.2.1
      exact ⟨hp.mono fun v h => ⟨h, .inl h1⟩, varies_one_add_pow h1 h2 h3 hp⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have M := (Laws.offLog E).alg
    have L := LogCalc.offLog E
    simp [rule6_listRule4, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r, env "f" = f, env "m" = m at *
    obtain ⟨rfl, hfm, hc, hn, hd, he, hr⟩ := hcs
    have hfm : (∃ k : ℤ, r + -1 = k) ∨ _ := hfm.imp_left fun ⟨k, h⟩ => ⟨k, (Interp.complex.toInt?_eq _ _).1 h⟩
    have hpow : ∀ v, _ → _ → _ := fun v h h' => M.mul_base f v (r + -1) hfm h
      (by simpa using K.shift_defined v r (-1) h')
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨⟨⟨h.1.2.1, .inl hd⟩, h.2.1⟩, h.1.1.2.1, ?_⟩,
      .inl (K.ne_zero _ _ h.1.2.1)⟩, fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ?_, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.1.2.2
    · have h1 := (hpow v h.1.1.1 h.1.2.1).1
      exact ⟨⟨⟨⟨h1, ⟨h.1.2.1, .inl hd⟩, h.2.1⟩, h.1.1.2⟩, .inl ⟨he, hr⟩⟩, h1, .inl ⟨he, hr⟩⟩
    · have h := (hF.and hD).self_of_nhds
      have h0 := ne_zero_of_or K h.1.2.2
      have ht := K.ne_zero _ _ h.1.2.1
      have hY : HasDerivAt (fun v => 1 + e * (offLogPower E).pow v r * d⁻¹) (e * (r * (offLogPower E).pow t r * t⁻¹) * d⁻¹) t :=
        ((((K.hasDerivAt_var h.1.2.1).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have h1 : 1 + e * (offLogPower E).pow t r * d⁻¹ ≠ 0 := L.ln_ne _ h.2.1
      refine hasDerivAt_form (deriv_ln_mul_pow K (A := (offLogPower E).pow f (r + -1) * (e * r)⁻¹)
        (B := -(b * (offLogPower E).pow f (r + -1) * n * p * (e * r)⁻¹)) (L.ln _ (show (offLog E).lnDefined (1 + e * (offLogPower E).pow t r * d⁻¹) from h.2.1)) hY
        (deriv_add_ln_pow K L a b h.1.1.2.1.1 h.1.1.2.1.2) h.1.1.2.2 hΦ (by ring)) (fun v => by ring) ?_
      rw [(hpow t h.1.1.1 h.1.2.1).2, ← sub_eq_add_neg, K.pow_sub_one _ ht]
      generalize (offLogPower E).pow t r = T at *
      field_simp

/-- RUBI 3.1.4 #4, with `ln|·|` over ℝ. -/
theorem rule6_listRule4_real_form_v2fractional_real :
    rule6_listRule4_real_form.HoldsFX rule6_listRule4_real_form.heads .real :=
  ⟨by simp [Supported, rule6_listRule4_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have M := PowerAlg.realWith E
    have L := LogCalc.realWith E
    simp [rule6_listRule4_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r, env "f" = f, env "m" = m at *
    obtain ⟨rfl, hfm, hc, hn, hd, he, hr⟩ := hcs
    have hfm : (∃ k : ℤ, r + -1 = k) ∨ _ := hfm.imp_left fun ⟨k, h⟩ => ⟨k, (Interp.real.toInt?_eq _ _).1 h⟩
    have hy : ∀ w : ℝ, d + e * w ≠ 0 → 1 + e * w * d⁻¹ ≠ 0 := fun w h h2 => h (by
      field_simp at h2
      linear_combination h2)
    have hpow : ∀ v, _ → _ → _ := fun v h h' => M.mul_base f v (r + -1) hfm h
      (by simpa using K.shift_defined v r (-1) h')
    refine ⟨hF.mono fun v h => ⟨⟨⟨⟨h.2.1, .inl hd⟩, hy _ (ne_zero_of_or K h.2.2)⟩, h.1.2.1, ?_⟩,
      .inl (K.ne_zero _ _ h.2.1)⟩, fun Φ hΦ => ⟨hF.mono fun v h => ?_, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.2.2
    · have h1 := (hpow v h.1.1 h.2.1).1
      exact ⟨⟨⟨⟨h1, ⟨h.2.1, .inl hd⟩, hy _ (ne_zero_of_or K h.2.2)⟩, h.1.2⟩, .inl ⟨he, hr⟩⟩, h1, .inl ⟨he, hr⟩⟩
    · have h := hF.self_of_nhds
      have h0 := ne_zero_of_or K h.2.2
      have ht := K.ne_zero _ _ h.2.1
      have hY : HasDerivAt (fun v => 1 + e * (PowerExt.realWith E).pow v r * d⁻¹) (e * (r * (PowerExt.realWith E).pow t r * t⁻¹) * d⁻¹) t :=
        ((((K.hasDerivAt_var h.2.1).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have h1 : 1 + e * (PowerExt.realWith E).pow t r * d⁻¹ ≠ 0 := hy _ h0
      refine hasDerivAt_form (deriv_ln_mul_pow K (A := (PowerExt.realWith E).pow f (r + -1) * (e * r)⁻¹)
        (B := -(b * (PowerExt.realWith E).pow f (r + -1) * n * p * (e * r)⁻¹)) (Real.hasDerivAt_log h1) hY
        (deriv_add_ln_pow K L a b h.1.2.1.1 h.1.2.1.2) h.1.2.2 hΦ (by ring)) (fun v => by ring) ?_
      rw [(hpow t h.1.1 h.2.1).2, ← sub_eq_add_neg, K.pow_sub_one _ ht]
      generalize (PowerExt.realWith E).pow t r = T at *
      field_simp⟩

/-- RUBI 3.1.5 #5, off the branch cuts. -/
theorem rule6_listRule5Section3_1_5_v2fractional_complex :
    rule6_listRule5Section3_1_5.HoldsFX rule6_listRule5Section3_1_5.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule6_listRule5Section3_1_5.heads])
    (fun E _ => cutThin_add (by decide) fun env hcs t hF => by
      have K := PowerCalc.complexWith E
      simp [rule6_listRule5Section3_1_5, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
      obtain ⟨-, -, -, -, h1, h2, h3⟩ := hcs
      have hp := hF.mono fun v h => h.2.1
      exact ⟨hp.mono fun v h => ⟨h, .inl h1⟩, varies_one_add_pow h1 h2 h3 hp⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have M := (Laws.offLog E).alg
    have L := LogCalc.offLog E
    simp [rule6_listRule5Section3_1_5, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r, env "f" = f, env "m" = m at *
    obtain ⟨rfl, hfm, hc, hn, hd, he, hr⟩ := hcs
    have hfm : (∃ k : ℤ, r + -1 = k) ∨ _ := hfm.imp_left fun ⟨k, h⟩ => ⟨k, (Interp.complex.toInt?_eq _ _).1 h⟩
    have hpow : ∀ v, _ → _ → _ := fun v h h' => M.mul_base f v (r + -1) hfm h
      (by simpa using K.shift_defined v r (-1) h')
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨⟨⟨h.1.2.1, .inl hd⟩, h.2.1⟩, h.1.1.2.1, ?_⟩,
      .inl (K.ne_zero _ _ h.1.2.1)⟩, fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ?_, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.1.2.2
    · have h1 := (hpow v h.1.1.1 h.1.2.1).1
      exact ⟨⟨⟨⟨h1, ⟨h.1.2.1, .inl hd⟩, h.2.1⟩, h.1.1.2⟩, .inl ⟨he, hr⟩⟩, h1, .inl ⟨he, hr⟩⟩
    · have h := (hF.and hD).self_of_nhds
      have h0 := ne_zero_of_or K h.1.2.2
      have ht := K.ne_zero _ _ h.1.2.1
      have hY : HasDerivAt (fun v => 1 + e * (offLogPower E).pow v r * d⁻¹) (e * (r * (offLogPower E).pow t r * t⁻¹) * d⁻¹) t :=
        ((((K.hasDerivAt_var h.1.2.1).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have h1 : 1 + e * (offLogPower E).pow t r * d⁻¹ ≠ 0 := L.ln_ne _ h.2.1
      refine hasDerivAt_form (deriv_ln_mul_pow K (A := (offLogPower E).pow f (r + -1) * (e * r)⁻¹)
        (B := -(b * (offLogPower E).pow f (r + -1) * n * p * (e * r)⁻¹)) (L.ln _ (show (offLog E).lnDefined (1 + e * (offLogPower E).pow t r * d⁻¹) from h.2.1)) hY
        (deriv_add_ln_pow K L a b h.1.1.2.1.1 h.1.1.2.1.2) h.1.1.2.2 hΦ (by ring)) (fun v => by ring) ?_
      rw [(hpow t h.1.1.1 h.1.2.1).2, ← sub_eq_add_neg, K.pow_sub_one _ ht]
      generalize (offLogPower E).pow t r = T at *
      field_simp

/-- RUBI 3.1.5 #5, with `ln|·|` over ℝ. -/
theorem rule6_listRule5Section3_1_5_real_form_v2fractional_real :
    rule6_listRule5Section3_1_5_real_form.HoldsFX rule6_listRule5Section3_1_5_real_form.heads .real :=
  ⟨by simp [Supported, rule6_listRule5Section3_1_5_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have M := PowerAlg.realWith E
    have L := LogCalc.realWith E
    simp [rule6_listRule5Section3_1_5_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r, env "f" = f, env "m" = m at *
    obtain ⟨rfl, hfm, hc, hn, hd, he, hr⟩ := hcs
    have hfm : (∃ k : ℤ, r + -1 = k) ∨ _ := hfm.imp_left fun ⟨k, h⟩ => ⟨k, (Interp.real.toInt?_eq _ _).1 h⟩
    have hy : ∀ w : ℝ, d + e * w ≠ 0 → 1 + e * w * d⁻¹ ≠ 0 := fun w h h2 => h (by
      field_simp at h2
      linear_combination h2)
    have hpow : ∀ v, _ → _ → _ := fun v h h' => M.mul_base f v (r + -1) hfm h
      (by simpa using K.shift_defined v r (-1) h')
    refine ⟨hF.mono fun v h => ⟨⟨⟨⟨h.2.1, .inl hd⟩, hy _ (ne_zero_of_or K h.2.2)⟩, h.1.2.1, ?_⟩,
      .inl (K.ne_zero _ _ h.2.1)⟩, fun Φ hΦ => ⟨hF.mono fun v h => ?_, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.2.2
    · have h1 := (hpow v h.1.1 h.2.1).1
      exact ⟨⟨⟨⟨h1, ⟨h.2.1, .inl hd⟩, hy _ (ne_zero_of_or K h.2.2)⟩, h.1.2⟩, .inl ⟨he, hr⟩⟩, h1, .inl ⟨he, hr⟩⟩
    · have h := hF.self_of_nhds
      have h0 := ne_zero_of_or K h.2.2
      have ht := K.ne_zero _ _ h.2.1
      have hY : HasDerivAt (fun v => 1 + e * (PowerExt.realWith E).pow v r * d⁻¹) (e * (r * (PowerExt.realWith E).pow t r * t⁻¹) * d⁻¹) t :=
        ((((K.hasDerivAt_var h.2.1).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have h1 : 1 + e * (PowerExt.realWith E).pow t r * d⁻¹ ≠ 0 := hy _ h0
      refine hasDerivAt_form (deriv_ln_mul_pow K (A := (PowerExt.realWith E).pow f (r + -1) * (e * r)⁻¹)
        (B := -(b * (PowerExt.realWith E).pow f (r + -1) * n * p * (e * r)⁻¹)) (Real.hasDerivAt_log h1) hY
        (deriv_add_ln_pow K L a b h.1.2.1.1 h.1.2.1.2) h.1.2.2 hΦ (by ring)) (fun v => by ring) ?_
      rw [(hpow t h.1.1 h.2.1).2, ← sub_eq_add_neg, K.pow_sub_one _ ht]
      generalize (PowerExt.realWith E).pow t r = T at *
      field_simp⟩

/-- RUBI 3.1.4 #8, off the branch cuts. -/
theorem rule13_listRule8_v2fractional_complex :
    rule13_listRule8.HoldsFX rule13_listRule8.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule13_listRule8.heads])
    (fun E _ => cutThin_add (by decide) fun env hcs t hF => by
      have K := PowerCalc.complexWith E
      simp [rule13_listRule8, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
      obtain ⟨-, -, h1, h2, h3⟩ := hcs
      have hp := hF.mono fun v h => h.2.1
      exact ⟨hp.mono fun v h => ⟨h, .inl ⟨h2, (PowerAlg.complexWith E).ne_zero _ _ h⟩⟩, varies_one_add_inv_pow h1 h2 h3 hp⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have M := (Laws.offLog E).alg
    have L := LogCalc.offLog E
    simp [rule13_listRule8, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r at *
    obtain ⟨hc, hn, hd, he, hr⟩ := hcs
    have hx : ∀ v, (¬v = 0 ∧ ¬d + e * (offLogPower E).pow v r = 0 ∨ (offLogPower E).powDefined (v * (d + e * (offLogPower E).pow v r)) (-1)) →
      v * (d + e * (offLogPower E).pow v r) ≠ 0 := fun v h => h.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨⟨⟨h.1.2.1, .inl ⟨he, M.ne_zero _ _ h.1.2.1⟩⟩, h.2.1⟩, h.1.1.1, ?_⟩,
      .inl (K.ne_zero _ _ h.1.2.1)⟩, fun Φ hΦ => ⟨(hF.and hD).mono fun v h =>
        ⟨⟨⟨⟨h.1.2.1, .inl ⟨he, M.ne_zero _ _ h.1.2.1⟩⟩, h.2.1⟩, h.1.1⟩, .inl ⟨hd, hr⟩⟩, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.1.2
    · have h := (hF.and hD).self_of_nhds
      have h0 := right_ne_zero_of_mul (hx t h.1.2.2)
      have ht := K.ne_zero _ _ h.1.2.1
      have hT := M.ne_zero _ _ h.1.2.1
      have hY : HasDerivAt (fun v => 1 + d * (e * (offLogPower E).pow v r)⁻¹) (-(d * r * (e * (offLogPower E).pow t r)⁻¹ * t⁻¹)) t :=
        ((((((K.hasDerivAt_var h.1.2.1).const_mul e).fun_inv (mul_ne_zero he hT)).const_mul d).const_add 1)).congr_deriv
          (by field_simp)
      have h1 : 1 + d * (e * (offLogPower E).pow t r)⁻¹ ≠ 0 := L.ln_ne _ h.2.1
      refine hasDerivAt_form (deriv_ln_mul_pow K (A := -(d * r)⁻¹)
        (B := b * n * p * (d * r)⁻¹) (L.ln _ (show (offLog E).lnDefined (1 + d * (e * (offLogPower E).pow t r)⁻¹) from h.2.1)) hY
        (deriv_add_ln_pow K L a b h.1.1.1.1 h.1.1.1.2) h.1.1.2 hΦ (by ring)) (fun v => by ring) ?_
      generalize (offLogPower E).pow t r = T at *
      field_simp
      rw [add_comm (e * T) d, mul_div_assoc, div_self h0, mul_one]

/-- RUBI 3.1.4 #8, with `ln|·|` over ℝ. -/
theorem rule13_listRule8_real_form_v2fractional_real :
    rule13_listRule8_real_form.HoldsFX rule13_listRule8_real_form.heads .real :=
  ⟨by simp [Supported, rule13_listRule8_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have M := PowerAlg.realWith E
    have L := LogCalc.realWith E
    simp [rule13_listRule8_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r at *
    obtain ⟨hc, hn, hd, he, hr⟩ := hcs
    have hy : ∀ w : ℝ, w ≠ 0 → d + e * w ≠ 0 → 1 + d * (e * w)⁻¹ ≠ 0 := fun w h0 h h2 => h (by
      have h3 : (1 + d * (e * w)⁻¹) * (e * w) = d + e * w := by
        field_simp
        ring
      rw [← h3, h2, zero_mul])
    have hx : ∀ v, (¬v = 0 ∧ ¬d + e * (PowerExt.realWith E).pow v r = 0 ∨ (PowerExt.realWith E).powDefined (v * (d + e * (PowerExt.realWith E).pow v r)) (-1)) →
      v * (d + e * (PowerExt.realWith E).pow v r) ≠ 0 := fun v h => h.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
    refine ⟨hF.mono fun v h => ⟨⟨⟨⟨h.2.1, .inl ⟨he, M.ne_zero _ _ h.2.1⟩⟩, hy _ (M.ne_zero _ _ h.2.1) (right_ne_zero_of_mul (hx v h.2.2))⟩, h.1.1, ?_⟩,
      .inl (K.ne_zero _ _ h.2.1)⟩, fun Φ hΦ => ⟨hF.mono fun v h =>
        ⟨⟨⟨⟨h.2.1, .inl ⟨he, M.ne_zero _ _ h.2.1⟩⟩, hy _ (M.ne_zero _ _ h.2.1) (right_ne_zero_of_mul (hx v h.2.2))⟩, h.1⟩, .inl ⟨hd, hr⟩⟩, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.2
    · have h := hF.self_of_nhds
      have h0 := right_ne_zero_of_mul (hx t h.2.2)
      have ht := K.ne_zero _ _ h.2.1
      have hT := M.ne_zero _ _ h.2.1
      have hY : HasDerivAt (fun v => 1 + d * (e * (PowerExt.realWith E).pow v r)⁻¹) (-(d * r * (e * (PowerExt.realWith E).pow t r)⁻¹ * t⁻¹)) t :=
        ((((((K.hasDerivAt_var h.2.1).const_mul e).fun_inv (mul_ne_zero he hT)).const_mul d).const_add 1)).congr_deriv
          (by field_simp)
      have h1 : 1 + d * (e * (PowerExt.realWith E).pow t r)⁻¹ ≠ 0 := hy _ hT h0
      refine hasDerivAt_form (deriv_ln_mul_pow K (A := -(d * r)⁻¹)
        (B := b * n * p * (d * r)⁻¹) (Real.hasDerivAt_log h1) hY
        (deriv_add_ln_pow K L a b h.1.1.1 h.1.1.2) h.1.2 hΦ (by ring)) (fun v => by ring) ?_
      generalize (PowerExt.realWith E).pow t r = T at *
      field_simp
      rw [add_comm (e * T) d, mul_div_assoc, div_self h0, mul_one]⟩

/-- RUBI 3.1.5 #14, off the branch cuts. -/
theorem rule13_listRule14Section3_1_5_v2fractional_complex :
    rule13_listRule14Section3_1_5.HoldsFX rule13_listRule14Section3_1_5.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule13_listRule14Section3_1_5.heads])
    (fun E _ => cutThin_add (by decide) fun env hcs t hF => by
      have K := PowerCalc.complexWith E
      simp [rule13_listRule14Section3_1_5, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
      obtain ⟨-, -, h1, h2, h3⟩ := hcs
      have hp := hF.mono fun v h => h.2.1
      exact ⟨hp.mono fun v h => ⟨h, .inl ⟨h2, (PowerAlg.complexWith E).ne_zero _ _ h⟩⟩, varies_one_add_inv_pow h1 h2 h3 hp⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have M := (Laws.offLog E).alg
    have L := LogCalc.offLog E
    simp [rule13_listRule14Section3_1_5, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r at *
    obtain ⟨hc, hn, hd, he, hr⟩ := hcs
    have hx : ∀ v, (¬v = 0 ∧ ¬d + e * (offLogPower E).pow v r = 0 ∨ (offLogPower E).powDefined (v * (d + e * (offLogPower E).pow v r)) (-1)) →
      v * (d + e * (offLogPower E).pow v r) ≠ 0 := fun v h => h.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨⟨⟨h.1.2.1, .inl ⟨he, M.ne_zero _ _ h.1.2.1⟩⟩, h.2.1⟩, h.1.1.1, ?_⟩,
      .inl (K.ne_zero _ _ h.1.2.1)⟩, fun Φ hΦ => ⟨(hF.and hD).mono fun v h =>
        ⟨⟨⟨⟨h.1.2.1, .inl ⟨he, M.ne_zero _ _ h.1.2.1⟩⟩, h.2.1⟩, h.1.1⟩, .inl ⟨hd, hr⟩⟩, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.1.2
    · have h := (hF.and hD).self_of_nhds
      have h0 := right_ne_zero_of_mul (hx t h.1.2.2)
      have ht := K.ne_zero _ _ h.1.2.1
      have hT := M.ne_zero _ _ h.1.2.1
      have hY : HasDerivAt (fun v => 1 + d * (e * (offLogPower E).pow v r)⁻¹) (-(d * r * (e * (offLogPower E).pow t r)⁻¹ * t⁻¹)) t :=
        ((((((K.hasDerivAt_var h.1.2.1).const_mul e).fun_inv (mul_ne_zero he hT)).const_mul d).const_add 1)).congr_deriv
          (by field_simp)
      have h1 : 1 + d * (e * (offLogPower E).pow t r)⁻¹ ≠ 0 := L.ln_ne _ h.2.1
      refine hasDerivAt_form (deriv_ln_mul_pow K (A := -(d * r)⁻¹)
        (B := b * n * p * (d * r)⁻¹) (L.ln _ (show (offLog E).lnDefined (1 + d * (e * (offLogPower E).pow t r)⁻¹) from h.2.1)) hY
        (deriv_add_ln_pow K L a b h.1.1.1.1 h.1.1.1.2) h.1.1.2 hΦ (by ring)) (fun v => by ring) ?_
      generalize (offLogPower E).pow t r = T at *
      field_simp
      rw [add_comm (e * T) d, mul_div_assoc, div_self h0, mul_one]

/-- RUBI 3.1.5 #14, with `ln|·|` over ℝ. -/
theorem rule13_listRule14Section3_1_5_real_form_v2fractional_real :
    rule13_listRule14Section3_1_5_real_form.HoldsFX rule13_listRule14Section3_1_5_real_form.heads .real :=
  ⟨by simp [Supported, rule13_listRule14Section3_1_5_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have M := PowerAlg.realWith E
    have L := LogCalc.realWith E
    simp [rule13_listRule14Section3_1_5_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r at *
    obtain ⟨hc, hn, hd, he, hr⟩ := hcs
    have hy : ∀ w : ℝ, w ≠ 0 → d + e * w ≠ 0 → 1 + d * (e * w)⁻¹ ≠ 0 := fun w h0 h h2 => h (by
      have h3 : (1 + d * (e * w)⁻¹) * (e * w) = d + e * w := by
        field_simp
        ring
      rw [← h3, h2, zero_mul])
    have hx : ∀ v, (¬v = 0 ∧ ¬d + e * (PowerExt.realWith E).pow v r = 0 ∨ (PowerExt.realWith E).powDefined (v * (d + e * (PowerExt.realWith E).pow v r)) (-1)) →
      v * (d + e * (PowerExt.realWith E).pow v r) ≠ 0 := fun v h => h.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
    refine ⟨hF.mono fun v h => ⟨⟨⟨⟨h.2.1, .inl ⟨he, M.ne_zero _ _ h.2.1⟩⟩, hy _ (M.ne_zero _ _ h.2.1) (right_ne_zero_of_mul (hx v h.2.2))⟩, h.1.1, ?_⟩,
      .inl (K.ne_zero _ _ h.2.1)⟩, fun Φ hΦ => ⟨hF.mono fun v h =>
        ⟨⟨⟨⟨h.2.1, .inl ⟨he, M.ne_zero _ _ h.2.1⟩⟩, hy _ (M.ne_zero _ _ h.2.1) (right_ne_zero_of_mul (hx v h.2.2))⟩, h.1⟩, .inl ⟨hd, hr⟩⟩, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.2
    · have h := hF.self_of_nhds
      have h0 := right_ne_zero_of_mul (hx t h.2.2)
      have ht := K.ne_zero _ _ h.2.1
      have hT := M.ne_zero _ _ h.2.1
      have hY : HasDerivAt (fun v => 1 + d * (e * (PowerExt.realWith E).pow v r)⁻¹) (-(d * r * (e * (PowerExt.realWith E).pow t r)⁻¹ * t⁻¹)) t :=
        ((((((K.hasDerivAt_var h.2.1).const_mul e).fun_inv (mul_ne_zero he hT)).const_mul d).const_add 1)).congr_deriv
          (by field_simp)
      have h1 : 1 + d * (e * (PowerExt.realWith E).pow t r)⁻¹ ≠ 0 := hy _ hT h0
      refine hasDerivAt_form (deriv_ln_mul_pow K (A := -(d * r)⁻¹)
        (B := b * n * p * (d * r)⁻¹) (Real.hasDerivAt_log h1) hY
        (deriv_add_ln_pow K L a b h.1.1.1 h.1.1.2) h.1.2 hΦ (by ring)) (fun v => by ring) ?_
      generalize (PowerExt.realWith E).pow t r = T at *
      field_simp
      rw [add_comm (e * T) d, mul_div_assoc, div_self h0, mul_one]⟩

end OSR.Rubi.S3_1_4
