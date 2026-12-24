module

public import OSR.Rubi.C2.S2_2.Stated
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.ExponentialRules
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 2.2: integration by parts with a logarithm -/

namespace OSR.Rubi.S2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} {F' : Expr}

/-- The derivative of `(F ^ (g (e + f x))) ^ n`. -/
theorem deriv_nested (K : PowerCalc I P) (C : FunCalc I) {F e f g n t : 𝕜} (hX : HasExp I P F)
    (h : P.powDefined (P.pow F (g * (e + f * t))) n) :
    HasDerivAt (fun v => P.pow (P.pow F (g * (e + f * v))) n)
      (P.pow (P.pow F (g * (e + f * t))) n * (n * I.ln F * (g * f))) t := by
  have h0 := hX.ne_zero C (g * (e + f * t))
  refine (deriv_pow_comp K (hX.deriv C
    ((hasStrictDerivAt_affine e f t).const_mul g).hasDerivAt) h).congr_deriv ?_
  field_simp

/-- The integration by parts of 2.2 #1. -/
theorem deriv_log_parts (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I P)
    {F a b c d e f g m n t : 𝕜} {φ : 𝕜 → 𝕜}
    (ha : a ≠ 0) (hb : b ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0) (hn : n ≠ 0) (h1 : F ≠ 1)
    (hX : HasExp I P F) (hm : P.powDefined (c + d * t) m)
    (hW : P.powDefined (P.pow F (g * (e + f * t))) n)
    (hz : 1 + b * P.pow (P.pow F (g * (e + f * t))) n * a⁻¹ ≠ 0)
    (hln : HasDerivAt I.ln (1 + b * P.pow (P.pow F (g * (e + f * t))) n * a⁻¹)⁻¹
      (1 + b * P.pow (P.pow F (g * (e + f * t))) n * a⁻¹))
    (hφ : HasDerivAt φ (P.pow (c + d * t) (m + -1) *
      I.ln (1 + b * P.pow (P.pow F (g * (e + f * t))) n * a⁻¹)) t) :
    HasDerivAt (fun v => P.pow (c + d * v) m * (b * f * g * n * I.ln F)⁻¹ *
        I.ln (1 + b * P.pow (P.pow F (g * (e + f * v))) n * a⁻¹) +
          -(d * m * (b * f * g * n * I.ln F)⁻¹ * φ v))
      (P.pow (c + d * t) m * P.pow (P.pow F (g * (e + f * t))) n *
        (a + b * P.pow (P.pow F (g * (e + f * t))) n)⁻¹) t := by
  have hL := B.ln_ne _ hX.1 h1
  have hu := K.ne_zero _ _ hm
  have h2 := hln.comp t
    ((((deriv_nested K C hX hW).const_mul b).mul_const a⁻¹).const_add 1)
  refine ((((deriv_monomial K hm).mul_const (b * f * g * n * I.ln F)⁻¹).fun_mul h2).fun_add
    (hφ.const_mul (d * m * (b * f * g * n * I.ln F)⁻¹)).fun_neg).congr_deriv ?_
  have h3 : P.pow (c + d * t) (m + -1) = P.pow (c + d * t) m / (c + d * t) := by
    rw [← sub_eq_add_neg, K.pow_sub_one _ hu]
  have h4 : a + b * P.pow (P.pow F (g * (e + f * t))) n =
      a * (1 + b * P.pow (P.pow F (g * (e + f * t))) n * a⁻¹) := by field_simp
  rw [h3, h4]
  simp only [Function.comp]
  generalize I.ln (1 + b * P.pow (P.pow F (g * (e + f * t))) n * a⁻¹) = Y
  generalize 1 + b * P.pow (P.pow F (g * (e + f * t))) n * a⁻¹ = Z at *
  field_simp
  ring

/-- Somewhere an exponential function with any constant factor is as small as one likes. -/
theorem exists_small_exp {a b c d k l : ℝ} (hk : k ≠ 0) (h : c ≠ 0 ∨ d ≠ 0) :
    ∃ s, ∀ᶠ v in 𝓝 s, c + d * v ≠ 0 ∧ 0 < 1 + b * Real.exp (l + k * v) * a⁻¹ := by
  have h1 : Tendsto (fun s : ℝ => 1 + b * Real.exp (l + k * (-s / k)) * a⁻¹) atTop (𝓝 1) := by
    have h2 : Tendsto (fun s : ℝ => Real.exp (l + -s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot)
    have h3 := ((h2.const_mul b).mul_const a⁻¹).const_add 1
    simp only [mul_zero, zero_mul, add_zero] at h3
    exact h3.congr fun s => by rw [mul_div_cancel₀ _ hk]
  have h2 : ∀ᶠ s : ℝ in atTop, c + d * (-s / k) ≠ 0 := by
    by_cases hd : d = 0
    · exact .of_forall fun s => by simpa [hd] using h
    · filter_upwards [eventually_ne_atTop (c * k / d)] with s hs h0
      refine hs ?_
      field_simp at h0 ⊢
      linear_combination -h0
  obtain ⟨s, h3, h4⟩ := (h2.and (h1.eventually (lt_mem_nhds one_pos))).exists
  refine ⟨-s / k, ((by fun_prop : ContinuousAt (fun v => c + d * v) _).eventually_ne h3).and
    ((by fun_prop : ContinuousAt (fun v => 1 + b * Real.exp (l + k * v) * a⁻¹) _).eventually
      (lt_mem_nhds h4))⟩

theorem hasExp_nested (B : ExpBase I P) {F e f g t : 𝕜} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, P.powDefined F (g * (e + f * v))) : HasExp I P F :=
  B.of_deriv ((hasStrictDerivAt_affine e f t).const_mul g).hasDerivAt (mul_ne_zero hg hf) h

/-- The argument of the logarithm in the result is not constant. -/
theorem varies_nested (E : Ext ℂ) {F a b e f g n t : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hf : f ≠ 0)
    (hg : g ≠ 0) (hn : n ≠ 0) (h1 : F ≠ 1)
    (hF : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined F (g * (e + f * v)) ∧
      (PowerExt.complexWith E).powDefined ((PowerExt.complexWith E).pow F (g * (e + f * v))) n) :
    Varies t fun v => 1 + b * (PowerExt.complexWith E).pow
      ((PowerExt.complexWith E).pow F (g * (e + f * v))) n * a⁻¹ := by
  have hX := hasExp_nested (ExpBase.complex E) hf hg (hF.mono fun _ h => h.1)
  refine ⟨fun v => b * ((PowerExt.complexWith E).pow ((PowerExt.complexWith E).pow F (g * (e + f * v))) n *
    (n * (Interp.complex.withExt E).ln F * (g * f))) * a⁻¹, nhdsWithin_le_nhds (hF.mono fun v h => ⟨?_, ?_⟩)⟩
  · exact (((deriv_nested (PowerCalc.complexWith E) (FunCalc.complexWith E) hX h.2).const_mul
      b).mul_const a⁻¹).const_add 1
  · exact mul_ne_zero (mul_ne_zero hb (mul_ne_zero ((PowerAlg.complexWith E).ne_zero _ _ h.2)
      (mul_ne_zero (mul_ne_zero hn ((ExpBase.complex E).ln_ne _ hX.1 h1)) (mul_ne_zero hg hf))))
      (inv_ne_zero ha)

/-- Over ℝ some interval is off the cut. -/
theorem exists_off_cut (E : Ext ℝ) {F a b c d e f g m n t : ℝ} (ha : a ≠ 0) (hf : f ≠ 0)
    (hg : g ≠ 0) (hn : n ≠ 0) (h1 : F ≠ 1)
    (hm : ∃ k : ℤ, (Interp.real.withExt E).toInt? m = some k)
    (hQ : (PowerExt.realWith E).powDefined (c + d * t) m)
    (hF : ∀ᶠ v in 𝓝 t, (PowerExt.realWith E).powDefined F (g * (e + f * v))) :
    ∃ s, ∀ᶠ v in 𝓝 s, (PowerExt.realWith E).powDefined (c + d * v) m ∧
      (PowerExt.realWith E).powDefined F (g * (e + f * v)) ∧
      (PowerExt.realWith E).powDefined ((PowerExt.realWith E).pow F (g * (e + f * v))) n ∧
      a + b * (PowerExt.realWith E).pow ((PowerExt.realWith E).pow F (g * (e + f * v))) n ≠ 0 ∧
      0 < 1 + b * (PowerExt.realWith E).pow ((PowerExt.realWith E).pow F (g * (e + f * v))) n * a⁻¹ := by
  have hX := hasExp_nested (ExpBase.real E) hf hg hF
  have hF0 : 0 < F := hX.1
  have hL : Real.log F ≠ 0 := (ExpBase.real E).ln_ne _ hX.1 h1
  obtain ⟨k, hk⟩ := hm
  have hk := ((Interp.real.withExt E).toInt?_eq _ _).1 hk
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    exact (PowerCalc.realWith E).ne_zero _ _ hQ (by simp [h.1, h.2])
  obtain ⟨s, hs⟩ := exists_small_exp (a := a) (b := b) (l := Real.log F * (g * e) * n)
    (mul_ne_zero (mul_ne_zero hL (mul_ne_zero hg hf)) hn) hcd
  refine ⟨s, hs.mono fun v h => ?_⟩
  have h3 : (F ^ (g * (e + f * v))) ^ n = Real.exp (Real.log F * (g * e) * n + Real.log F * (g * f) * n * v) := by
    rw [← Real.rpow_mul hF0.le, Real.rpow_def_of_pos hF0]
    congr 1
    ring
  have h4 : 0 < 1 + b * (F ^ (g * (e + f * v))) ^ n * a⁻¹ := h3 ▸ h.2
  refine ⟨.inr ⟨h.1, k, hk⟩, .inl hF0, .inl (Real.rpow_pos_of_pos hF0 _), fun h5 => h4.ne' ?_, h4⟩
  change a + b * (F ^ (g * (e + f * v))) ^ n = 0 at h5
  field_simp
  rw [mul_zero]
  exact h5

/-- RUBI 2.2 #1 -/
theorem rule1_offCut (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (B : ExpBase I P)
    (O : OffCuts I P rule1.body F'
      [.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g")
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.var "a") (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule1.conditions F' rule1.result rule1.integrals := by
  intro env hcs t hF
  rw [O.val]
  replace hF := O.eventually hF
  simp [rule1, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  obtain ⟨-, ha, hb, hf, hg, hn, h1⟩ := hcs
  have hX : HasExp I P F := hasExp_nested B hf hg (hF.mono fun _ h => h.1.1.2.1)
  have hL := B.ln_ne _ hX.1 h1
  have hm : ∀ v, P.powDefined (c + d * v) m → P.powDefined (c + d * v) (m + -1) := fun v h =>
    (A.combo K 1 0 (-1) (m + -1) h h (by push_cast; ring)).1
  refine ⟨hF.mono fun v h => ⟨hm v h.1.1.1, ⟨h.1.1.2, .inl ha⟩, h.2.1.1⟩, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · filter_upwards [hF] with v h
    simp [h.1.1, h.2.1.1, hX.1, ha, hb, hf, hg, hn, hL]
  · have h0 := hF.self_of_nhds
    exact deriv_log_parts K C B ha hb hf hg hn h1 hX h0.1.1.1 h0.1.1.2.2 (h0.2.ne_zero C) h0.2.strict.hasDerivAt hΦ

/-- RUBI 2.2 #1 -/
theorem rule1_listRule1_offCut (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (B : ExpBase I P)
    (O : OffCuts I P rule1_listRule1.body F'
      [.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g")
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.var "a") (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule1_listRule1.conditions F' rule1_listRule1.result rule1_listRule1.integrals := by
  intro env hcs t hF
  rw [O.val]
  replace hF := O.eventually hF
  simp [rule1_listRule1, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  obtain ⟨-, ha, hb, hf, hg, hn, h1⟩ := hcs
  have hX : HasExp I P F := hasExp_nested B hf hg (hF.mono fun _ h => h.1.1.2.1)
  have hL := B.ln_ne _ hX.1 h1
  have hm : ∀ v, P.powDefined (c + d * v) m → P.powDefined (c + d * v) (m + -1) := fun v h =>
    (A.combo K 1 0 (-1) (m + -1) h h (by push_cast; ring)).1
  refine ⟨hF.mono fun v h => ⟨hm v h.1.1.1, ⟨h.1.1.2, .inl ha⟩, h.2.1.1⟩, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · filter_upwards [hF] with v h
    simp [h.1.1, h.2.1.1, hX.1, ha, hb, hf, hg, hn, hL]
  · have h0 := hF.self_of_nhds
    exact deriv_log_parts K C B ha hb hf hg hn h1 hX h0.1.1.1 h0.1.1.2.2 (h0.2.ne_zero C) h0.2.strict.hasDerivAt hΦ

theorem rule1_v2fractional_real : rule1.HoldsFX rule1.heads .real :=
  ⟨by simp [Supported, rule1.heads], fun E _ => ⟨by
      intro env hcs ⟨t, ht⟩
      simp only [definedF_cutAway_real, List.mem_singleton, forall_eq]
      have K := PowerCalc.realWith E
      simp [rule1, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs ht ⊢
      obtain ⟨hm, ha, hb, hf, hg, hn, h1⟩ := hcs
      obtain ⟨s, hs⟩ := exists_off_cut E (b := env "b") ha hf hg hn h1 hm ht.self_of_nhds.1.1
        (ht.mono fun _ h => h.1.2.1)
      exact ⟨s, hs.mono fun v ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨h1, h2, h3⟩, ⟨h2, h3⟩, .inl h4⟩, ⟨⟨h2, h3⟩, .inl ha⟩, h5⟩⟩,
    rule1_offCut (PowerCalc.realWith E) (PowerAlg.realWith E) (FunCalc.realWith E) (ExpBase.real E)
      (.real_cut E _ _)⟩⟩

theorem rule1_v2fractional_complex : rule1.HoldsFX rule1.heads .complex :=
  ⟨by simp [Supported, rule1.heads], fun E _ => ⟨cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      simp [rule1, CondF, DefinedF, evalF, (PowerCalc.complexWith E).pow_neg_one, -eventually_and] at hcs hF ⊢
      obtain ⟨-, ha, hb, hf, hg, hn, h1⟩ := hcs
      exact ⟨hF.mono fun v h => ⟨h.1.2, .inl ha⟩,
        varies_nested E ha hb hf hg hn h1 (hF.mono fun _ h => h.1.2)⟩,
    rule1_offCut (PowerCalc.complexWith E) (PowerAlg.complexWith E) (FunCalc.complexWith E) (ExpBase.complex E)
      (.complex E _ _)⟩⟩

theorem rule1_listRule1_v2fractional_real : rule1_listRule1.HoldsFX rule1_listRule1.heads .real :=
  ⟨by simp [Supported, rule1_listRule1.heads], fun E _ => ⟨by
      intro env hcs ⟨t, ht⟩
      simp only [definedF_cutAway_real, List.mem_singleton, forall_eq]
      have K := PowerCalc.realWith E
      simp [rule1_listRule1, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs ht ⊢
      obtain ⟨hm, ha, hb, hf, hg, hn, h1⟩ := hcs
      obtain ⟨s, hs⟩ := exists_off_cut E (b := env "b") ha hf hg hn h1 hm ht.self_of_nhds.1.1
        (ht.mono fun _ h => h.1.2.1)
      exact ⟨s, hs.mono fun v ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨h1, h2, h3⟩, ⟨h2, h3⟩, .inl h4⟩, ⟨⟨h2, h3⟩, .inl ha⟩, h5⟩⟩,
    rule1_listRule1_offCut (PowerCalc.realWith E) (PowerAlg.realWith E) (FunCalc.realWith E) (ExpBase.real E)
      (.real_cut E _ _)⟩⟩

theorem rule1_listRule1_v2fractional_complex : rule1_listRule1.HoldsFX rule1_listRule1.heads .complex :=
  ⟨by simp [Supported, rule1_listRule1.heads], fun E _ => ⟨cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      simp [rule1_listRule1, CondF, DefinedF, evalF, (PowerCalc.complexWith E).pow_neg_one, -eventually_and] at hcs hF ⊢
      obtain ⟨-, ha, hb, hf, hg, hn, h1⟩ := hcs
      exact ⟨hF.mono fun v h => ⟨h.1.2, .inl ha⟩,
        varies_nested E ha hb hf hg hn h1 (hF.mono fun _ h => h.1.2)⟩,
    rule1_listRule1_offCut (PowerCalc.complexWith E) (PowerAlg.complexWith E) (FunCalc.complexWith E) (ExpBase.complex E)
      (.complex E _ _)⟩⟩

end OSR.Rubi.S2_2
