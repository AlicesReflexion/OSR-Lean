module

public import OSR.Toolkit.BranchCuts
public import OSR.Rubi.C8.S8_9.Lemmas
public import OSR.Rubi.C8.S8_9.Stated
public import OSR.Toolkit.MathlibImports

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

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule30_holdsF [CharZero 𝕜] {W : 𝕜 → 𝕜} {D : Set 𝕜} {Off : 𝕜 → Prop}
    (hP : ∀ u, P.powDefined u (1 / 2) ↔ Off u) (K : PowerCalc I P) (wc : ProductLogCalc I W D)
    (hln : ∀ z, Off z → I.lnDefined z ∧ z ≠ 0 ∧ HasDerivAt I.ln z⁻¹ z) :
    AntiderivHoldsUnderF I P "x" rule30.conditions (cutAway rule30.body
      [.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])]) rule30.result := by
  refine antiderivHoldsUnderF_cutAway hP fun env hcs t hF => ?_
  have hd := ne_of_condF hcs "d" (by simp [rule30])
  have ha := ne_of_condF hcs "a" (by simp [rule30])
  have hx : ∀ᶠ v in 𝓝 t, env "a" * v ∈ D ∧ Off (W (env "a" * v)) := hF.mono fun v hv => by
    simpa [DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom] using
      hv.2 _ (List.mem_singleton.2 rfl)
  obtain ⟨hD, hO⟩ := hx.self_of_nhds
  obtain ⟨-, hW, hl⟩ := hln _ hO
  have h1 := wc.one_add_ne _ hD
  have ht : t ≠ 0 := right_ne_zero_of_mul (wc.arg_ne _ hD hW)
  refine ⟨hx.mono fun v hv => ?_, ?_⟩
  · simpa [rule30, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, hd, hv.1] using
      (hln _ hv.2).1
  · have h2 := (hl.comp t ((wc.deriv _ hD hW).comp t ((hasDerivAt_id' t).const_mul
      (env "a")))).mul_const (env "d")⁻¹
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
    · simp only [rule30, evalF, evalArgsF, wc.head, K.pow_neg_one, Function.update_self, ne_eq,
        String.reduceEq, not_false_eq_true, Function.update_of_ne, Int.cast_one, Int.cast_neg]
      have h3 : env "d" + env "d" * W (env "a" * t) ≠ 0 := by
        rw [show env "d" + env "d" * W (env "a" * t) = env "d" * (1 + W (env "a" * t)) by ring]
        exact mul_ne_zero hd h1
      field_simp
    · simp [rule30, evalF, evalArgsF, wc.head, K.pow_neg_one]

theorem rule30_covers (E : Ext ℝ) (hE : E.Admits HeadSem.real [Heads.productLog]) :
    CutCovers (Interp.real.withExt E) (PowerExt.realWith E) "x" rule30.conditions rule30.body
      [.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])] := by
  intro env hcs _
  have wc := ProductLogCalc.real hE
  have hd := ne_of_condF hcs "d" (by simp [rule30])
  have ha := ne_of_condF hcs "a" (by simp [rule30])
  have h1 : ∀ᶠ v in 𝓝 (env "a")⁻¹, 0 < env "a" * v :=
    ((continuous_const.mul continuous_id).tendsto _).eventually
      (lt_mem_nhds (by simp [ha]))
  refine ⟨_, h1.mono fun v hv => (definedF_cutAway_real _ _).2 ?_⟩
  have hD : -Real.exp (-1) < env "a" * v := by linarith [Real.exp_pos (-1)]
  have hW : 0 < Heads.realProductLog (env "a" * v) := by
    have h2 := Heads.realProductLog_mul_exp hD
    exact pos_of_mul_pos_left (h2 ▸ hv) (Real.exp_pos _).le
  have hv0 : v ≠ 0 := right_ne_zero_of_mul hv.ne'
  have h3 : env "d" + env "d" * Heads.realProductLog (env "a" * v) ≠ 0 := by
    rw [show env "d" + env "d" * Heads.realProductLog (env "a" * v) =
      env "d" * (1 + Heads.realProductLog (env "a" * v)) by ring]
    exact mul_ne_zero hd (by linarith)
  constructor
  · simp [rule30, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, hD, hv0, h3]
  · simpa [DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, hD] using hW

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨supported_real, fun E hE => ⟨rule30_covers E hE, rule30_holdsF half_real
    (PowerCalc.realWith E) (ProductLogCalc.real hE)
    fun _ hz => ⟨hz, hz.ne', Real.hasDerivAt_log hz.ne'⟩⟩⟩

theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  ⟨supported_complex, fun E hE => ⟨cutThin_within (x := "x") (by decide) fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have wc := ProductLogCalc.complex hE
      have ha := ne_of_condF hcs "a" (by simp [rule30])
      have hD : ∀ᶠ v in 𝓝 t, env "a" * v ∈ Heads.productLogPlane :=
        (hF (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])) (by decide)).mono fun v hv => by
          simpa [rule30, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.dom] using hv
      have h0 : ∀ᶠ v in 𝓝[≠] t, v ≠ 0 := by
        rcases eq_or_ne t 0 with rfl | h
        · exact self_mem_nhdsWithin
        · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)
      refine ⟨fun v => Heads.complexProductLog (env "a" * v) / (env "a" * v *
        (1 + Heads.complexProductLog (env "a" * v))) * (env "a" * 1), ?_⟩
      filter_upwards [nhdsWithin_le_nhds hD, h0] with v hv hv0
      have hz := mul_ne_zero ha hv0
      have hW := wc.ne_zero _ hv hz
      refine ⟨((wc.deriv _ hv hW).comp v ((hasDerivAt_id' v).const_mul
        (env "a"))).congr_of_eventuallyEq (.of_forall fun u => ?_), ?_⟩
      · simp [rule30, evalF, evalArgsF, wc.head]
      · exact mul_ne_zero (div_ne_zero hW (mul_ne_zero hz (wc.one_add_ne _ hv))) (by simpa using ha),
    rule30_holdsF half_complex (PowerCalc.complexWith E) (ProductLogCalc.complex hE)
      fun _ hz => ⟨Complex.slitPlane_ne_zero hz, Complex.slitPlane_ne_zero hz,
        Complex.hasDerivAt_log hz⟩⟩⟩

end

end OSR.Rubi.S8_9
