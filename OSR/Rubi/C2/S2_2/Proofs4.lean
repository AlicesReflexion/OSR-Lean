module

public import OSR.Rubi.C2.S2_2.Proofs3
public import OSR.Rubi.C2.S2_2.Stated3
public import OSR.Toolkit.LogAbs

@[expose] public section
noncomputable section

/-! # Rubi section 2.2: integration by parts with a logarithm that is real everywhere -/

namespace OSR.Rubi.S2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 2.2 #1, also where `1 + b (F ^ (g (e + f x))) ^ n/a` is negative. -/
theorem rule1_real_form_v2fractional_real : rule1_real_form.HoldsFX rule1_real_form.heads .real :=
  ⟨by simp [Supported, rule1_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have A := PowerAlg.realWith E
    have C := FunCalc.realWith E
    have B := ExpBase.real E
    simp [rule1_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and,
      -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "m" = m, env "n" = n at *
    obtain ⟨ha, hb, hf, hg, hn, h1⟩ := hcs
    have hX : HasExp _ _ F := hasExp_nested B hf hg (hF.mono fun _ h => h.1.2.1)
    have hL := B.ln_ne _ hX.1 h1
    have hz : ∀ W : ℝ, a + b * W ≠ 0 → 1 + b * W * a⁻¹ ≠ 0 := fun W h h2 => h (by
      field_simp at h2
      linear_combination h2)
    refine ⟨hF.mono fun v h => ⟨(A.combo K 1 0 (-1) (m + -1) h.1.1 h.1.1 (by push_cast; ring)).1,
      ⟨h.1.2, .inl ha⟩, hz _ (h.2.2.elim id (K.ne_zero _ _))⟩, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · filter_upwards [hF] with v h
      simp [h.1, hX.1, ha, hb, hf, hg, hn, hL, hz _ (h.2.2.elim id (K.ne_zero _ _))]
    · have h0 := hF.self_of_nhds
      have hZ := hz _ (h0.2.2.elim id (K.ne_zero _ _))
      exact deriv_log_parts K C B ha hb hf hg hn h1 hX h0.1.1 h0.1.2.2 hZ (Real.hasDerivAt_log hZ) hΦ⟩

/-- RUBI 2.2 #1, also where `1 + b (F ^ (g (e + f x))) ^ n/a` is negative. -/
theorem rule1_listRule1_real_form_v2fractional_real : rule1_listRule1_real_form.HoldsFX rule1_listRule1_real_form.heads .real :=
  ⟨by simp [Supported, rule1_listRule1_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have A := PowerAlg.realWith E
    have C := FunCalc.realWith E
    have B := ExpBase.real E
    simp [rule1_listRule1_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and,
      -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "m" = m, env "n" = n at *
    obtain ⟨ha, hb, hf, hg, hn, h1⟩ := hcs
    have hX : HasExp _ _ F := hasExp_nested B hf hg (hF.mono fun _ h => h.1.2.1)
    have hL := B.ln_ne _ hX.1 h1
    have hz : ∀ W : ℝ, a + b * W ≠ 0 → 1 + b * W * a⁻¹ ≠ 0 := fun W h h2 => h (by
      field_simp at h2
      linear_combination h2)
    refine ⟨hF.mono fun v h => ⟨(A.combo K 1 0 (-1) (m + -1) h.1.1 h.1.1 (by push_cast; ring)).1,
      ⟨h.1.2, .inl ha⟩, hz _ (h.2.2.elim id (K.ne_zero _ _))⟩, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · filter_upwards [hF] with v h
      simp [h.1, hX.1, ha, hb, hf, hg, hn, hL, hz _ (h.2.2.elim id (K.ne_zero _ _))]
    · have h0 := hF.self_of_nhds
      have hZ := hz _ (h0.2.2.elim id (K.ne_zero _ _))
      exact deriv_log_parts K C B ha hb hf hg hn h1 hX h0.1.1 h0.1.2.2 hZ (Real.hasDerivAt_log hZ) hΦ⟩

end OSR.Rubi.S2_2
