module

public import OSR.Rubi.C8.S8_9.Lemmas
public import OSR.Rubi.C8.S8_9.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.ReciprocalSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 8.9: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerCalc`) and the
product logarithm (`ProductLogCalc`); the statements over ℝ and over ℂ are its two instances. -/

namespace OSR.Rubi.S8_9

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {W : 𝕜 → 𝕜} {D : Set 𝕜}

theorem rule29_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) (oc : OrdCalc I) (neg : I.lt (-1) 0) :
    AntiderivRecHoldsF I P "x" rule29.conditions
      rule29.body rule29.result
      rule29.integrals := by
  intro env hcs t hF
  simp [rule29, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "d" = d, env "m" = m at *
  obtain ⟨hm, -, ha⟩ := hcs
  obtain ⟨hM, hD, hQ⟩ := hF
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hWx : ∀ᶠ x in 𝓝 t, ¬W (a * x) = 0 := by
    filter_upwards [hM, hD] with x h1 h2
    exact wc.ne_zero _ h2 (mul_ne_zero ha (K.ne_zero _ _ h1))
  have hW := hWx.self_of_nhds
  have ht := K.ne_zero _ _ hM.self_of_nhds
  have hm1 : m + 1 ≠ 0 := fun h =>
    oc.ne _ _ (oc.trans _ _ _ neg hm) (by linear_combination -h)
  have hR : ∀ᶠ x in 𝓝 t, ¬W (a * x) = 0 ∧ ¬d + d * W (a * x) = 0 ∨
      P.powDefined (W (a * x) * (d + d * W (a * x))) (-1) := by
    filter_upwards [hWx, hQ] with x h1 h2
    exact Or.inl ⟨h1, K.ne_of_closed_neg_one h2⟩
  have hR' : ∀ᶠ x in 𝓝 t, (¬d = 0 ∧ ¬m + 1 = 0) ∧ ¬W (a * x) = 0 ∨
      P.powDefined (d * (m + 1) * W (a * x)) (-1) := hWx.mono fun x h => Or.inl ⟨⟨hd, hm1⟩, h⟩
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hw := (wc.deriv _ hD.self_of_nhds hW).comp t ((hasDerivAt_id t).const_mul a)
  have H := (((K.hasDerivAt_var hM1.self_of_nhds).fun_mul (hw.fun_inv hW)).mul_const
    (d * (m + 1))⁻¹).fun_add (hΦ.const_mul (-(m * (m + 1)⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [Function.comp, id, mul_inv]; ring)
  simp only [Function.comp, id]
  rw [K.pow_add_one m ht]
  generalize W (a * t) = w at *
  field_simp
  ring

theorem rule29_v2fractional_real :
    CRule.HoldsFX rule29.heads rule29 .real :=
  ⟨supported_real, fun E hE => rule29_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)
    (ordCalc_realWith E)
    (by simp [Interp.withExt, Interp.real])⟩

theorem rule29_v2fractional_complex :
    CRule.HoldsFX rule29.heads rule29 .complex :=
  ⟨supported_complex, fun E hE => rule29_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)
    (ordCalc_complexWith E)
    (by simp [Interp.withExt, Interp.complex])⟩

theorem rule31_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule31.conditions
      rule31.body rule31.result
      rule31.integrals := by
  intro env hcs t hF
  simp [rule31, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "d" = d, env "m" = m at *
  obtain ⟨hm, -⟩ := hcs
  obtain ⟨hM, hD, hQ⟩ := hF
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hm1 : m + 1 ≠ 0 := fun h => oc.ne _ _ hm (by linear_combination h)
  have ht := K.ne_zero _ _ hM.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((K.hasDerivAt_var hM1.self_of_nhds).mul_const (d * (m + 1))⁻¹).fun_add hΦ.fun_neg
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_one m ht]
  generalize W (a * t) = w at *
  field_simp
  ring

theorem rule31_v2fractional_real :
    CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨supported_real, fun E hE => rule31_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)
    (ordCalc_realWith E)⟩

theorem rule31_v2fractional_complex :
    CRule.HoldsFX rule31.heads rule31 .complex :=
  ⟨supported_complex, fun E hE => rule31_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)
    (ordCalc_complexWith E)⟩

theorem rule35_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivHoldsUnderF I P "x" rule35.conditions
      rule35.body rule35.result := by
  intro env hcs t hF
  simp [rule35, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨-, -, hn, hp, -⟩ := hcs
  obtain ⟨⟨⟨hN, hD⟩, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW : d + d * W (a * P.pow t n) ≠ 0 :=
    hQ.self_of_nhds.elim (·.2) fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have ht := K.ne_zero _ _ hN.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have H := (wc.hasDerivAt_pow_monomial K hN.self_of_nhds hD.self_of_nhds
    hP.self_of_nhds).mul_const (d * n * p)⁻¹
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  field_simp

theorem rule35_v2fractional_real :
    CRule.HoldsFX rule35.heads rule35 .real :=
  ⟨supported_real, fun E hE => rule35_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)⟩

theorem rule35_v2fractional_complex :
    CRule.HoldsFX rule35.heads rule35 .complex :=
  ⟨supported_complex, fun E hE => rule35_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)⟩

theorem rule36_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivHoldsUnderF I P "x" rule36.conditions
      rule36.body rule36.result := by
  intro env hcs t hF
  simp [rule36, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hm, hmn, -⟩ := hcs
  obtain ⟨⟨hM, ⟨hN, hD⟩, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_neg_one h
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hm1 : m + 1 ≠ 0 := fun h => hm (by linear_combination h)
  refine ⟨by tauto, ?_⟩
  have H := (wc.hasDerivAt_pow_mul_pow_monomial K hM.self_of_nhds hN.self_of_nhds hD.self_of_nhds
    hP1.self_of_nhds).mul_const (c * (d * (m + 1))⁻¹)
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [show (p + -1) * n = -(m + 1) by linear_combination hmn, K.pow_add_neg_one p hcW]
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  field_simp
  ring

theorem rule36_v2fractional_real :
    CRule.HoldsFX rule36.heads rule36 .real :=
  ⟨supported_real, fun E hE => rule36_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)⟩

theorem rule36_v2fractional_complex :
    CRule.HoldsFX rule36.heads rule36 .complex :=
  ⟨supported_complex, fun E hE => rule36_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)⟩

theorem rule40_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) :
    AntiderivRecHoldsF I P "x" rule40.conditions
      rule40.body rule40.result
      rule40.integrals := by
  intro env hcs t hF
  simp [rule40, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hm, -⟩ := hcs
  obtain ⟨⟨hM, ⟨hN, hD⟩, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_neg_one h
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hm1 : m + 1 ≠ 0 := fun h => hm (by linear_combination h)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_pow_mul_pow_monomial K hM.self_of_nhds hN.self_of_nhds hD.self_of_nhds
    hP1.self_of_nhds).mul_const (c * (d * (m + 1))⁻¹)).fun_add
    (hΦ.const_mul (-(c * (m + n * (p + -1) + 1) * (m + 1)⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_neg_one p hcW] at *
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  field_simp
  ring

theorem rule40_v2fractional_real :
    CRule.HoldsFX rule40.heads rule40 .real :=
  ⟨supported_real, fun E hE => rule40_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)⟩

theorem rule40_v2fractional_complex :
    CRule.HoldsFX rule40.heads rule40 .complex :=
  ⟨supported_complex, fun E hE => rule40_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)⟩

theorem rule41_holdsF (K : PowerCalc I P) (wc : ProductLogCalc I W D) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule41.conditions
      rule41.body rule41.result
      rule41.integrals := by
  intro env hcs t hF
  simp [rule41, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨hn, hlt⟩, -⟩ := hcs
  obtain ⟨⟨hM, ⟨hN, hD⟩, hP⟩, -, hQ⟩ := hF
  have hcW := K.ne_zero _ _ hP.self_of_nhds
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hdW := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hd : d ≠ 0 := fun h => hdW (by rw [h]; ring)
  have hP1 := hP.mono fun _ h => K.defined_add_one h
  have hM1 := hM.mono fun _ h => K.defined_add_one h
  have hm1 : m + n * p + 1 ≠ 0 := by
    replace hn := K.ne_of_closed_neg_one hn
    intro h
    refine oc.ne _ _ hlt ?_
    field_simp
    linear_combination h
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := ((wc.hasDerivAt_pow_mul_pow_monomial K hM.self_of_nhds hN.self_of_nhds hD.self_of_nhds
    hP.self_of_nhds).mul_const (d * (m + n * p + 1))⁻¹).fun_add
    (hΦ.const_mul (-(m + 1) * (c * (m + n * p + 1))⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  rw [K.pow_add_one p hcW] at *
  generalize P.pow _ p = q at *
  generalize W (a * P.pow t n) = w at *
  generalize hs : m + n * p + 1 = s at *
  field_simp
  subst hs
  ring

theorem rule41_v2fractional_real :
    CRule.HoldsFX rule41.heads rule41 .real :=
  ⟨supported_real, fun E hE => rule41_holdsF
    (PowerCalc.realWith E) (ProductLogCalc.real hE)
    (ordCalc_realWith E)⟩

theorem rule41_v2fractional_complex :
    CRule.HoldsFX rule41.heads rule41 .complex :=
  ⟨supported_complex, fun E hE => rule41_holdsF
    (PowerCalc.complexWith E) (ProductLogCalc.complex hE)
    (ordCalc_complexWith E)⟩

end

/-! Rules whose substitution is `y = 1/x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule34_substF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerInv P) :
    AntiderivSubstHoldsF I P rule34.x rule34.conditions rule34.body rule34.result
      rule34.integrals rule34.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_occurs "n" (by decide) hd; ⟨hv, .one_mul
    (.inv_pow_mul K A R hv (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.head _ (.cons (.app2 _ (.var
    rfl) (.inv_pow R)) .nil)))))⟩

theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads, Heads.productLog], fun E _ =>
    rule34_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E) (PowerInv.realWith E)⟩

theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  ⟨by simp [Supported, rule34.heads, Heads.productLog], fun E _ =>
    rule34_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E) (PowerInv.complexWith E)⟩

theorem rule43_substF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerInv P) :
    AntiderivSubstHoldsF I P rule43.x rule43.conditions rule43.body rule43.result
      rule43.integrals rule43.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_occurs "n" (by decide) hd; ⟨hv, .right_comm (.pow
    (.app2 _ (.var rfl) (.head _ (.cons (.app2 _ (.var rfl) (.inv_pow R)) .nil))) (.var rfl) (by
    decide)) (.inv_pow_mul K A R hv (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.head _ (.cons (.app2
    _ (.var rfl) (.inv_pow R)) .nil)))))⟩

theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads, Heads.productLog], fun E _ =>
    rule43_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E) (PowerInv.realWith E)⟩

theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  ⟨by simp [Supported, rule43.heads, Heads.productLog], fun E _ =>
    rule43_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E) (PowerInv.complexWith E)⟩

end

end OSR.Rubi.S8_9
