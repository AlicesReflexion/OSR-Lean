module

public import OSR.Toolkit.General
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C7.S7_3_2.Stated3
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_2

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- What the rules with `arctanh` use about it, for ℝ and ℂ. -/
theorem arctanh_real (E : Ext ℝ) (u : ℝ) (h : (Interp.real.withExt E).fnDefined .arctanh u) :
    (Interp.real.withExt E).fn .arctanh u = (Real.log (1 + u) - Real.log (1 - u)) / 2 := by
  have h : -1 < u ∧ u < 1 := h
  change Real.artanh u = _
  rw [Real.artanh_eq_half_log ⟨h.1.le, h.2.le⟩, Real.log_div (by linarith) (by linarith)]
  ring

/-- The two rules, for the argument `u = c x` or `1 / (c x)` with `x u' = k u`. -/
theorem polyLog_arctanh {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜} (pl : PolyLogCalc I L D)
    (hat : ∀ u, I.fnDefined .arctanh u → u ∈ D ∧ -u ∈ D ∧
      I.fn .arctanh u = (I.ln (1 + u) - I.ln (1 - u)) / 2)
    {u : 𝕜 → 𝕜} {a b k t : 𝕜} (h2 : (2 : 𝕜) ≠ 0) (ht : t ≠ 0) (hu0 : u t ≠ 0)
    (hu : HasDerivAt u (k * (u t / t)) t) (hd : I.fnDefined .arctanh (u t))
    (hl : HasDerivAt (fun v => a * I.ln v) (a * t⁻¹) t) :
    HasDerivAt (fun v => a * I.ln v + (-b * 2⁻¹ * L 2 (-u v) + b * 2⁻¹ * L 2 (u v)))
      ((a + k * (b * I.fn .arctanh (u t))) * t⁻¹) t := by
  obtain ⟨m1, m2, m3⟩ := hat _ hd
  have e1 := pl.hasDerivAt_mul (s := 1) (c := 1) (g := u) (by simpa using m1) hu0 hu
  have e2 := pl.hasDerivAt_mul (s := 1) (c := -1) (g := u) (by simpa using m2) hu0 hu
  simp only [one_mul, neg_one_mul, one_add_one_eq_two] at e1 e2
  rw [pl.one _ m1] at e1
  rw [pl.one _ m2, sub_neg_eq_add] at e2
  refine (hl.fun_add ((e2.const_mul (-b * 2⁻¹)).fun_add
    (e1.const_mul (b * 2⁻¹)))).congr_deriv ?_
  rw [m3]
  field_simp
  ring

theorem arctanh_mem_real (E : Ext ℝ) (u : ℝ) (h : (Interp.real.withExt E).fnDefined .arctanh u) :
    u ∈ {x : ℝ | x < 1} ∧ -u ∈ {x : ℝ | x < 1} ∧ (Interp.real.withExt E).fn .arctanh u =
      ((Interp.real.withExt E).ln (1 + u) - (Interp.real.withExt E).ln (1 - u)) / 2 :=
  have h1 : -1 < u ∧ u < 1 := h
  ⟨h1.2, show -u < 1 by linarith, arctanh_real E u h⟩

theorem arctanh_mem_complex (E : Ext ℂ) (u : ℂ)
    (h : (Interp.complex.withExt E).fnDefined .arctanh u) :
    u ∈ Heads.polyLogPlane ∧ -u ∈ Heads.polyLogPlane ∧ (Interp.complex.withExt E).fn .arctanh u =
      ((Interp.complex.withExt E).ln (1 + u) - (Interp.complex.withExt E).ln (1 - u)) / 2 := by
  have h1 : 1 + u ∈ Complex.slitPlane ∧ 1 - u ∈ Complex.slitPlane := h
  refine ⟨?_, ?_, rfl⟩
  · simpa using one_sub_mem_polyLogPlane (E := E) _ h1.2
  · simpa using one_sub_mem_polyLogPlane (E := E) _ h1.1

/-- The rule at a point near which `ln x` has a value and `a ln x` has the right derivative. -/
theorem rule1_near [CharZero 𝕜] {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜} (K : PowerCalc I P)
    (pl : PolyLogCalc I L D) (hat : ∀ u, I.fnDefined .arctanh u → u ∈ D ∧ -u ∈ D ∧
      I.fn .arctanh u = (I.ln (1 + u) - I.ln (1 - u)) / 2) {env : String → 𝕜} {t : 𝕜}
    (hc : env "c" ≠ 0) (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule1.body)
    (hl : ∀ᶠ v in 𝓝 t, I.lnDefined v)
    (hd : HasDerivAt (fun v => env "a" * I.ln v) (env "a" * t⁻¹) t) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule1.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule1.result)
        (evalF I P (Function.update env "x" t) rule1.body) t := by
  simp [rule1, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, pl.head, pl.dom,
    K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨ha, hx1⟩ := hF
  have hx0 : t ≠ 0 := K.ne_of_closed_neg_one hx1.self_of_nhds
  have hm := ha.mono fun v hv => hat _ hv
  have hu : HasDerivAt (fun v => c * v) (1 * (c * t / t)) t := by
    refine ((hasDerivAt_id' t).const_mul c).congr_deriv ?_
    field_simp
  have H := polyLog_arctanh pl hat (a := a) (b := b) (by norm_num) hx0 (by simp [hc, hx0]) hu
    ha.self_of_nhds hd
  have m1 := hm.mono fun v hv => hv.1
  have m2 := hm.mono fun v hv => hv.2.1
  refine ⟨?_, (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · exact ⟨⟨hl, m2⟩, m1⟩
  · ring
  · simp only [mul_inv_rev, neg_mul]
    ring

theorem rule1_holdsF [CharZero 𝕜] {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜} {Off : 𝕜 → Prop}
    (hP : ∀ u, P.powDefined u (1 / 2) ↔ Off u) (K : PowerCalc I P) (pl : PolyLogCalc I L D)
    (hat : ∀ u, I.fnDefined .arctanh u → u ∈ D ∧ -u ∈ D ∧
      I.fn .arctanh u = (I.ln (1 + u) - I.ln (1 - u)) / 2)
    (hln : ∀ z, Off z → I.lnDefined z ∧ HasDerivAt I.ln z⁻¹ z) :
    AntiderivHoldsUnderF I P "x" rule1.conditions (cutAway rule1.body [.var "x"])
      rule1.result := by
  refine antiderivHoldsUnderF_cutAway hP fun env hcs t hF => ?_
  have hx : ∀ᶠ v in 𝓝 t, Off v := hF.mono fun v hv => by
    simpa [evalF] using (hv.2 _ (List.mem_singleton.2 rfl)).2
  exact rule1_near K pl hat (ne_of_condF hcs "c" (by simp [rule1])) (hF.mono fun v hv => hv.1)
    (hx.mono fun v hv => (hln _ hv).1) ((hln _ hx.self_of_nhds).2.const_mul _)

/-- Over ℝ the rule keeps an interval: with a point `t` it keeps `|t|`. -/
theorem rule1_covers (E : Ext ℝ) : CutCovers (Interp.real.withExt E) (PowerExt.realWith E) "x"
    rule1.conditions rule1.body [.var "x"] := by
  rintro env hcs ⟨t, ht⟩
  have hc := ne_of_condF hcs "c" (by simp [rule1])
  have h0 : t ≠ 0 := by
    have := (ne_zero_of_definedF_inv_real (.var "x") (ht.mono fun v hv => hv.2)).self_of_nhds
    simpa [evalF] using this
  have hs : {v : ℝ | DefinedF (Interp.real.withExt E) (PowerExt.realWith E)
      (Function.update env "x" v) rule1.body} ∈ 𝓝 |t| := by
    rcases abs_choice t with h | h
    · rwa [h]
    · rw [h]
      have := (continuous_neg.tendsto (-t)).eventually (by simpa using ht)
      filter_upwards [this, isOpen_ne.mem_nhds (neg_ne_zero.2 h0)] with v hv hv0
      have K := PowerCalc.realWith E
      have hv1 : (PowerExt.realWith E).powDefined v (-1) := Or.inr ⟨hv0, -1, by norm_num⟩
      have hv2 : (PowerExt.realWith E).powDefined (env "c" * v) (-1) :=
        Or.inr ⟨mul_ne_zero hc hv0, -1, by norm_num⟩
      simp [rule1, DefinedF, evalF, K.pow_neg_one, Interp.withExt, Interp.real, hv1, hv2] at hv ⊢
      constructor <;> linarith [hv.1.1, hv.1.2]
  refine ⟨|t|, ?_⟩
  filter_upwards [hs, lt_mem_nhds (abs_pos.2 h0)] with v hv hv0
  exact (definedF_cutAway_real _ _).2 ⟨hv, by simpa [DefinedF, evalF] using hv0⟩

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨polyLog_supported_real, fun E hE => ⟨rule1_covers E, rule1_holdsF half_real
    (PowerCalc.realWith E) (PolyLogCalc.real hE) (arctanh_mem_real E)
    fun _ hz => ⟨hz, Real.hasDerivAt_log hz.ne'⟩⟩⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨polyLog_supported_complex, fun E hE => ⟨cutThin_within (x := "x") (by decide) fun env _ t _ e he => by
      obtain rfl := List.mem_singleton.1 he
      exact (Varies.var t).congr fun v => by simp [evalF],
    rule1_holdsF half_complex (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
      (arctanh_mem_complex E)
      fun _ hz => ⟨Complex.slitPlane_ne_zero hz, Complex.hasDerivAt_log hz⟩⟩⟩

theorem rule1_zero_constant_v2fractional_complex :
    CRule.HoldsFX rule1_zero_constant.heads rule1_zero_constant .complex := by
  refine ⟨polyLog_supported_complex, fun E hE env hcs t hF => ?_⟩
  have ha : env "a" = 0 := by
    have := hcs (.eq (.var "a") (.int 0)) (by simp [rule1_zero_constant])
    simpa [CondF, DefinedF, evalF] using this
  have h0 := ne_zero_of_definedF_inv (E := E) (env := env) (x := "x") (t := t) (.var "x") (hF.mono fun v hv => hv.2)
  exact rule1_near (PowerCalc.complexWith E) (PolyLogCalc.complex hE) (arctanh_mem_complex E)
    (ne_of_condF hcs "c" (by simp [rule1_zero_constant, rule1])) hF
    (h0.mono fun v hv => by simpa [evalF, Interp.withExt, Interp.complex] using hv)
    (by simpa [ha] using hasDerivAt_const t (0 : ℂ))

/-- The rule at a point near which `ln x` has a value and `a ln x` has the right derivative. -/
theorem rule2_near [CharZero 𝕜] {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜} (K : PowerCalc I P)
    (pl : PolyLogCalc I L D) (hat : ∀ u, I.fnDefined .arctanh u → u ∈ D ∧ -u ∈ D ∧
      I.fn .arctanh u = (I.ln (1 + u) - I.ln (1 - u)) / 2) {env : String → 𝕜} {t : 𝕜}
    (hc : env "c" ≠ 0) (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule2.body)
    (hl : ∀ᶠ v in 𝓝 t, I.lnDefined v)
    (hd : HasDerivAt (fun v => env "a" * I.ln v) (env "a" * t⁻¹) t) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule2.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule2.result)
        (evalF I P (Function.update env "x" t) rule2.body) t := by
  simp [rule2, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, pl.head, pl.dom,
    K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨hv1, ha⟩, hx1⟩ := hF
  have hx0 : t ≠ 0 := K.ne_of_closed_neg_one hx1.self_of_nhds
  have ha : ∀ᶠ v in 𝓝 t, I.fnDefined .arctanh ((c * v)⁻¹) := by simpa only [mul_inv_rev] using ha
  have hm := ha.mono fun v hv => hat _ hv
  have hu : HasDerivAt (fun v => (c * v)⁻¹) ((-1) * ((c * t)⁻¹ / t)) t := by
    refine (((hasDerivAt_id' t).const_mul c).fun_inv (mul_ne_zero hc hx0)).congr_deriv ?_
    field_simp
  have H := polyLog_arctanh pl hat (a := a) (b := -b) (by norm_num) hx0 (by simp [hc, hx0]) hu
    ha.self_of_nhds hd
  have m1 := hm.mono fun v hv => hv.1
  have m2 := hm.mono fun v hv => hv.2.1
  refine ⟨?_, (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · simp only [mul_inv_rev] at m1 m2
    exact ⟨⟨hl, hv1, m2⟩, hv1, m1⟩
  · ring
  · simp only [mul_inv_rev, neg_mul]
    ring

theorem rule2_holdsF [CharZero 𝕜] {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜} {Off : 𝕜 → Prop}
    (hP : ∀ u, P.powDefined u (1 / 2) ↔ Off u) (K : PowerCalc I P) (pl : PolyLogCalc I L D)
    (hat : ∀ u, I.fnDefined .arctanh u → u ∈ D ∧ -u ∈ D ∧
      I.fn .arctanh u = (I.ln (1 + u) - I.ln (1 - u)) / 2)
    (hln : ∀ z, Off z → I.lnDefined z ∧ HasDerivAt I.ln z⁻¹ z) :
    AntiderivHoldsUnderF I P "x" rule2.conditions (cutAway rule2.body [.var "x"])
      rule2.result := by
  refine antiderivHoldsUnderF_cutAway hP fun env hcs t hF => ?_
  have hx : ∀ᶠ v in 𝓝 t, Off v := hF.mono fun v hv => by
    simpa [evalF] using (hv.2 _ (List.mem_singleton.2 rfl)).2
  exact rule2_near K pl hat (ne_of_condF hcs "c" (by simp [rule2])) (hF.mono fun v hv => hv.1)
    (hx.mono fun v hv => (hln _ hv).1) ((hln _ hx.self_of_nhds).2.const_mul _)

/-- Over ℝ the rule keeps an interval: with a point `t` it keeps `|t|`. -/
theorem rule2_covers (E : Ext ℝ) : CutCovers (Interp.real.withExt E) (PowerExt.realWith E) "x"
    rule2.conditions rule2.body [.var "x"] := by
  rintro env hcs ⟨t, ht⟩
  have hc := ne_of_condF hcs "c" (by simp [rule2])
  have h0 : t ≠ 0 := by
    have := (ne_zero_of_definedF_inv_real (.var "x") (ht.mono fun v hv => hv.2)).self_of_nhds
    simpa [evalF] using this
  have hs : {v : ℝ | DefinedF (Interp.real.withExt E) (PowerExt.realWith E)
      (Function.update env "x" v) rule2.body} ∈ 𝓝 |t| := by
    rcases abs_choice t with h | h
    · rwa [h]
    · rw [h]
      have := (continuous_neg.tendsto (-t)).eventually (by simpa using ht)
      filter_upwards [this, isOpen_ne.mem_nhds (neg_ne_zero.2 h0)] with v hv hv0
      have K := PowerCalc.realWith E
      have hv1 : (PowerExt.realWith E).powDefined v (-1) := Or.inr ⟨hv0, -1, by norm_num⟩
      have hv2 : (PowerExt.realWith E).powDefined (env "c" * v) (-1) :=
        Or.inr ⟨mul_ne_zero hc hv0, -1, by norm_num⟩
      simp [rule2, DefinedF, evalF, K.pow_neg_one, Interp.withExt, Interp.real, hv1, hv2] at hv ⊢
      constructor <;> linarith [hv.1.2.1, hv.1.2.2]
  refine ⟨|t|, ?_⟩
  filter_upwards [hs, lt_mem_nhds (abs_pos.2 h0)] with v hv hv0
  exact (definedF_cutAway_real _ _).2 ⟨hv, by simpa [DefinedF, evalF] using hv0⟩

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨polyLog_supported_real, fun E hE => ⟨rule2_covers E, rule2_holdsF half_real
    (PowerCalc.realWith E) (PolyLogCalc.real hE) (arctanh_mem_real E)
    fun _ hz => ⟨hz, Real.hasDerivAt_log hz.ne'⟩⟩⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨polyLog_supported_complex, fun E hE => ⟨cutThin_within (x := "x") (by decide) fun env _ t _ e he => by
      obtain rfl := List.mem_singleton.1 he
      exact (Varies.var t).congr fun v => by simp [evalF],
    rule2_holdsF half_complex (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
      (arctanh_mem_complex E)
      fun _ hz => ⟨Complex.slitPlane_ne_zero hz, Complex.hasDerivAt_log hz⟩⟩⟩

theorem rule2_zero_constant_v2fractional_complex :
    CRule.HoldsFX rule2_zero_constant.heads rule2_zero_constant .complex := by
  refine ⟨polyLog_supported_complex, fun E hE env hcs t hF => ?_⟩
  have ha : env "a" = 0 := by
    have := hcs (.eq (.var "a") (.int 0)) (by simp [rule2_zero_constant])
    simpa [CondF, DefinedF, evalF] using this
  have h0 := ne_zero_of_definedF_inv (E := E) (env := env) (x := "x") (t := t) (.var "x") (hF.mono fun v hv => hv.2)
  exact rule2_near (PowerCalc.complexWith E) (PolyLogCalc.complex hE) (arctanh_mem_complex E)
    (ne_of_condF hcs "c" (by simp [rule2_zero_constant, rule2])) hF
    (h0.mono fun v hv => by simpa [evalF, Interp.withExt, Interp.complex] using hv)
    (by simpa [ha] using hasDerivAt_const t (0 : ℂ))

end

end OSR.Rubi.S7_3_2
