module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_5_2.Stated2
public import OSR.Rubi.C7.S7_5_2.Stated3
public import OSR.Toolkit.InverseHyperbolicSecantFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionTwoIntegrals
public import OSR.Toolkit.SharedTwoIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.2: integration by parts of the inverse hyperbolic secant of a function -/

namespace OSR.Rubi.S7_5_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule33` for a differentiable `u` that is constant on no interval, over ℝ off the points with `u² = 1`. -/
def rule33_nonconstant : CRule := {rule33 with
  id := rule33.id ++ "_nonconstant"
  conditions := rule33.conditions ++ innerConds (inverseU .arccosh)
  offCutReal := [oneSubSquare]}

/-- The heads `rule33_nonconstant` uses. -/
noncomputable def rule33_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule33_nonconstant_by_parts [CharZero 𝕜] (L : Laws I P) (hc' : CoshCalc I) (R : ReciprocalRoots I) (S : RootConjugate I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) (dn : ReadsNonconstant I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule33_nonconstant.body ∧ -1 + (I.ext.fn "u" [env "x"])⁻¹ ≠ 0)
    (hV : ∀ env, evalF I P env F = evalF I P env rule33_nonconstant.body) :
    AntiderivRecHoldsF I P "x" rule33_nonconstant.conditions F rule33_nonconstant.result rule33_nonconstant.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  replace hc := L.of_conds hc
  have hS := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => inverseHU_defined (f := .arccosh) L (by decide) ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hF.self_of_nhds
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, -⟩ := innerConds_facts dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => inverseHU_read L (by decide) (by decide) env v hv)
  have m0 := (D.and hu).mono fun v hv => (⟨hv.1.hasDerivAt, hv.2⟩ : HasDerivAt (fun w => I.ext.fn "u" [w]) _ v ∧ _)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  obtain ⟨h, hW⟩ := hc'.arcsech_at R S m2 u0 hf hS.self_of_nhds
  have hR := (m0.and hS).mono fun v hv => (hc'.arcsech_at R S hv.1.1 hv.1.2.2.1 hv.1.2.2.2 hv.2).1.ratio
  have hφ : HasDerivAt (fun v => I.root (1 + -I.ext.fn "u" [v] ^ 2) 2 *
      (I.ext.fn "u" [v] * I.root (-1 + (I.ext.fn "u" [v])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [v])⁻¹) 2)⁻¹) 0 t :=
    (hasDerivAt_const t (1 : 𝕜)).congr_of_eventuallyEq hR
  have hR0 := hR.self_of_nhds
  obtain ⟨r1, r2, -⟩ := hc'.root _ hf
  have k5 := h.sq.1
  have k6 := h.root_sq
  have k7 := h.prod_ne
  have k8 := h.prod
  have k9 : ¬I.ext.fn "u" [t] * I.root (-1 + (I.ext.fn "u" [t])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [t])⁻¹) 2 = 0 := by rw [mul_assoc, ← k8]; exact k7
  have k10 : ¬I.ext.fn "u" [t] * I.root (1 + -I.ext.fn "u" [t] ^ 2) 2 = 0 := by rw [k6]; exact mul_ne_zero u0 k7
  simp only [rule33_nonconstant, rule33] at ht ⊢
  read_rule at ht ⊢
  have hA := (hasDerivAt_id' t).fun_mul hW
  have hψ := hφ
  simp only [neg_one_mul, one_mul]
  refine ⟨fun v => v * I.fn .arccosh (I.ext.fn "u" [v])⁻¹, fun v => (I.root (1 + -I.ext.fn "u" [v] ^ 2) 2 * (I.ext.fn "u" [v] * I.root (-1 + (I.ext.fn "u" [v])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [v])⁻¹) 2)⁻¹), _, fun v z => ?_, hA, hψ, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    beta_reduce
    rw [hR0, k6]
    generalize I.root (1 + -I.ext.fn "u" [t]) 2 * I.root (1 + I.ext.fn "u" [t]) 2 = s at *
    generalize I.fn .arccosh (I.ext.fn "u" [t])⁻¹ = Y
    generalize I.ext.bind _ _ _ = W
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals first | assumption | tauto | ring1

theorem rule33_nonconstant_thin_real {E : Ext ℝ} (hE : E.Admits HeadSem.real rule33_nonconstant.heads) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" rule33_nonconstant.conditions rule33_nonconstant.body [oneSubSquare] :=
  cutThin_arcsech_real (by decide) (readsDifferentiable_real (by simp [rule33_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule33_nonconstant.heads]) hE)
    (inverseHU_read (.realWith E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rule33_nonconstant_v2fractional_real : CRule.HoldsFX rule33_nonconstant.heads rule33_nonconstant .real :=
  ⟨by simp [Supported, rule33_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rule33_nonconstant_thin_real hE).covers,
    rule33_nonconstant_by_parts (.realWith E) (CoshCalc.realWith E) (.real E) (.real E)
      (readsDerivative_real (by simp [rule33_nonconstant.heads]) hE) (readsDifferentiable_real (by simp [rule33_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule33_nonconstant.heads]) hE)
      (fun _ h => arcsech_offCut_real h) fun _ => evalF_cutAway _ _⟩⟩

/-- No interval is left out. -/
theorem rule33_nonconstant_offCutThin_real : rule33_nonconstant.OffCutThinReal rule33_nonconstant.heads := fun _ hE => rule33_nonconstant_thin_real hE

theorem rule33_nonconstant_v2fractional_complex : CRule.HoldsFX rule33_nonconstant.heads rule33_nonconstant .complex :=
  ⟨by simp [Supported, rule33_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE =>
    rule33_nonconstant_by_parts (.complexWith E) (CoshCalc.complexWith E) (.complex E) (.complex E)
      (readsDerivative_complex (by simp [rule33_nonconstant.heads]) hE) (readsDifferentiable_complex (by simp [rule33_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [rule33_nonconstant.heads]) hE)
      (fun env h => ⟨h, neg_one_add_ne_complex E _ (inverseHU_defined (f := .arccosh) (env := env) (v := env "x") (Laws.complexWith E) (by decide)
        (by rw [Function.update_eq_self]; exact (definedF_within _ (by decide)).1 h)).2.2⟩) fun _ => rfl⟩

/-- `rule35` for a differentiable `u` that is constant on no interval, over ℝ off the points with `u² = 1`. -/
def rule35_nonconstant : CRule := {rule35 with
  id := rule35.id ++ "_nonconstant"
  conditions := rule35.conditions ++ innerConds (inverseU .arccosh)
  offCutReal := [oneSubSquare]}

/-- The heads `rule35_nonconstant` uses. -/
noncomputable def rule35_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule35_nonconstant_by_parts [CharZero 𝕜] (L : Laws I P) (hc' : CoshCalc I) (R : ReciprocalRoots I) (S : RootConjugate I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) (dn : ReadsNonconstant I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule35_nonconstant.body ∧ -1 + (I.ext.fn "u" [env "x"])⁻¹ ≠ 0)
    (hV : ∀ env, evalF I P env F = evalF I P env rule35_nonconstant.body) :
    AntiderivRecHoldsF I P "x" rule35_nonconstant.conditions F rule35_nonconstant.result rule35_nonconstant.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  replace hc := L.of_conds hc
  have hS := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => inverseHU_defined (f := .arccosh) L (by decide) ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hF.self_of_nhds
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, -⟩ := innerConds_facts dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => inverseHU_read L (by decide) (by decide) env v hv)
  have m0 := (D.and hu).mono fun v hv => (⟨hv.1.hasDerivAt, hv.2⟩ : HasDerivAt (fun w => I.ext.fn "u" [w]) _ v ∧ _)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  obtain ⟨h, hW⟩ := hc'.arcsech_at R S m2 u0 hf hS.self_of_nhds
  have hR := (m0.and hS).mono fun v hv => (hc'.arcsech_at R S hv.1.1 hv.1.2.2.1 hv.1.2.2.2 hv.2).1.ratio
  have hφ : HasDerivAt (fun v => I.root (1 + -I.ext.fn "u" [v] ^ 2) 2 *
      (I.ext.fn "u" [v] * I.root (-1 + (I.ext.fn "u" [v])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [v])⁻¹) 2)⁻¹) 0 t :=
    (hasDerivAt_const t (1 : 𝕜)).congr_of_eventuallyEq hR
  have hR0 := hR.self_of_nhds
  obtain ⟨r1, r2, -⟩ := hc'.root _ hf
  have k5 := h.sq.1
  have k6 := h.root_sq
  have k7 := h.prod_ne
  have k8 := h.prod
  have k9 : ¬I.ext.fn "u" [t] * I.root (-1 + (I.ext.fn "u" [t])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [t])⁻¹) 2 = 0 := by rw [mul_assoc, ← k8]; exact k7
  have k10 : ¬I.ext.fn "u" [t] * I.root (1 + -I.ext.fn "u" [t] ^ 2) 2 = 0 := by rw [k6]; exact mul_ne_zero u0 k7
  simp only [rule35_nonconstant, rule35] at ht ⊢
  read_rule at ht ⊢
  have hU : P.powDefined (env "c" + env "d" * t) (env "m") := by tauto
  obtain ⟨p1, d0⟩ : env "m" + 1 ≠ 0 ∧ env "d" ≠ 0 := by
    have h1 := hc _ List.mem_cons_self
    have h2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [CondF, evalF, Int.cast_neg, Int.cast_one, Int.cast_zero, ne_eq] at h1 h2
    exact ⟨fun h => h1.2.2 (by linear_combination h), h2.2.2⟩
  obtain ⟨d1, e1⟩ := L.pow_succ_exponent hU
  have dU : HasDerivAt (fun v => env "c" + env "d" * v) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have q6 : ¬env "d" * (env "m" + 1) = 0 := mul_ne_zero d0 p1
  have q7 : ¬env "d" * (env "m" + 1) * I.ext.fn "u" [t] * I.root (-1 + (I.ext.fn "u" [t])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [t])⁻¹) 2 = 0 := by
    rw [mul_assoc, mul_assoc, ← mul_assoc (I.ext.fn "u" [t])]
    exact mul_ne_zero q6 k9
  have hA := ((L.deriv_pow dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (env "d" * (env "m" + 1))⁻¹
  have hψ := (hφ.const_mul (env "b" * (env "d" * (env "m" + 1))⁻¹)).congr_deriv (mul_zero _)
  simp only [neg_one_mul, one_mul]
  refine ⟨fun v => P.pow (env "c" + env "d" * v) (env "m" + 1) * (env "a" + env "b" * I.fn .arccosh (I.ext.fn "u" [v])⁻¹) * (env "d" * (env "m" + 1))⁻¹, fun v => env "b" * (env "d" * (env "m" + 1))⁻¹ * (I.root (1 + -I.ext.fn "u" [v] ^ 2) 2 * (I.ext.fn "u" [v] * I.root (-1 + (I.ext.fn "u" [v])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [v])⁻¹) 2)⁻¹), _, fun v z => ?_, hA, hψ, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    beta_reduce
    rw [show env "m" + 1 + -1 = env "m" by ring, e1]
    rw [hR0, k6]
    generalize P.pow (env "c" + env "d" * t) (env "m") = X
    generalize env "c" + env "d" * t = Z
    generalize env "m" + 1 = p at *
    generalize I.root (1 + -I.ext.fn "u" [t]) 2 * I.root (1 + I.ext.fn "u" [t]) 2 = s at *
    generalize I.fn .arccosh (I.ext.fn "u" [t])⁻¹ = Y
    generalize I.ext.bind _ _ _ = W
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals first | assumption | tauto | ring1

theorem rule35_nonconstant_thin_real {E : Ext ℝ} (hE : E.Admits HeadSem.real rule35_nonconstant.heads) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" rule35_nonconstant.conditions rule35_nonconstant.body [oneSubSquare] :=
  cutThin_arcsech_real (by decide) (readsDifferentiable_real (by simp [rule35_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule35_nonconstant.heads]) hE)
    (inverseHU_read (.realWith E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rule35_nonconstant_v2fractional_real : CRule.HoldsFX rule35_nonconstant.heads rule35_nonconstant .real :=
  ⟨by simp [Supported, rule35_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rule35_nonconstant_thin_real hE).covers,
    rule35_nonconstant_by_parts (.realWith E) (CoshCalc.realWith E) (.real E) (.real E)
      (readsDerivative_real (by simp [rule35_nonconstant.heads]) hE) (readsDifferentiable_real (by simp [rule35_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule35_nonconstant.heads]) hE)
      (fun _ h => arcsech_offCut_real h) fun _ => evalF_cutAway _ _⟩⟩

/-- No interval is left out. -/
theorem rule35_nonconstant_offCutThin_real : rule35_nonconstant.OffCutThinReal rule35_nonconstant.heads := fun _ hE => rule35_nonconstant_thin_real hE

theorem rule35_nonconstant_v2fractional_complex : CRule.HoldsFX rule35_nonconstant.heads rule35_nonconstant .complex :=
  ⟨by simp [Supported, rule35_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE =>
    rule35_nonconstant_by_parts (.complexWith E) (CoshCalc.complexWith E) (.complex E) (.complex E)
      (readsDerivative_complex (by simp [rule35_nonconstant.heads]) hE) (readsDifferentiable_complex (by simp [rule35_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [rule35_nonconstant.heads]) hE)
      (fun env h => ⟨h, neg_one_add_ne_complex E _ (inverseHU_defined (f := .arccosh) (env := env) (v := env "x") (Laws.complexWith E) (by decide)
        (by rw [Function.update_eq_self]; exact (definedF_within _ (by decide)).1 h)).2.2⟩) fun _ => rfl⟩

/-- `rule37` for a differentiable `u` that is constant on no interval, over ℝ off the points with `u² = 1`. -/
def rule37_nonconstant : CRule := {rule37 with
  id := rule37.id ++ "_nonconstant"
  conditions := rule37.conditions ++ innerConds (inverseUV .arccosh)
  offCutReal := [oneSubSquare]}

/-- The heads `rule37_nonconstant` uses. -/
noncomputable def rule37_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule37_nonconstant_by_parts [CharZero 𝕜] (L : Laws I P) (hc' : CoshCalc I) (R : ReciprocalRoots I) (S : RootConjugate I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) (dn : ReadsNonconstant I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule37_nonconstant.body ∧ -1 + (I.ext.fn "u" [env "x"])⁻¹ ≠ 0)
    (hV : ∀ env, evalF I P env F = evalF I P env rule37_nonconstant.body) :
    AntiderivSharedHoldsF I P "x" rule37_nonconstant.conditions F rule37_nonconstant.result rule37_nonconstant.integrals := by
  refine L.shared_two fun env hc t hF => ?_
  replace hc := L.of_conds hc
  have hS := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => inverseHU_defined (f := .arccosh) L (by decide) ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hF.self_of_nhds
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, -⟩ := innerConds_facts dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => inverseHUV_read L (by decide) (by decide) (by decide) env v hv)
  have m0 := (D.and hu).mono fun v hv => (⟨hv.1.hasDerivAt, hv.2⟩ : HasDerivAt (fun w => I.ext.fn "u" [w]) _ v ∧ _)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  obtain ⟨h, hW⟩ := hc'.arcsech_at R S m2 u0 hf hS.self_of_nhds
  have hR := (m0.and hS).mono fun v hv => (hc'.arcsech_at R S hv.1.1 hv.1.2.2.1 hv.1.2.2.2 hv.2).1.ratio
  have hφ : HasDerivAt (fun v => I.root (1 + -I.ext.fn "u" [v] ^ 2) 2 *
      (I.ext.fn "u" [v] * I.root (-1 + (I.ext.fn "u" [v])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [v])⁻¹) 2)⁻¹) 0 t :=
    (hasDerivAt_const t (1 : 𝕜)).congr_of_eventuallyEq hR
  have hR0 := hR.self_of_nhds
  obtain ⟨r1, r2, -⟩ := hc'.root _ hf
  have k5 := h.sq.1
  have k6 := h.root_sq
  have k7 := h.prod_ne
  have k8 := h.prod
  have k9 : ¬I.ext.fn "u" [t] * I.root (-1 + (I.ext.fn "u" [t])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [t])⁻¹) 2 = 0 := by rw [mul_assoc, ← k8]; exact k7
  have k10 : ¬I.ext.fn "u" [t] * I.root (1 + -I.ext.fn "u" [t] ^ 2) 2 = 0 := by rw [k6]; exact mul_ne_zero u0 k7
  simp only [rule37_nonconstant, rule37] at ht ⊢
  read_rule at ht ⊢
  have hA := (hW.const_mul (env "b")).const_add (env "a")
  have hψ := (hφ.const_mul (env "b")).congr_deriv (mul_zero _)
  simp only [neg_one_mul, one_mul]
  refine ⟨fun v => env "a" + env "b" * I.fn .arccosh (I.ext.fn "u" [v])⁻¹, fun v => env "b" * (I.root (1 + -I.ext.fn "u" [v] ^ 2) 2 * (I.ext.fn "u" [v] * I.root (-1 + (I.ext.fn "u" [v])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [v])⁻¹) 2)⁻¹), _, fun v y z => ?_, hA, hψ, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    intros
    beta_reduce
    rw [hR0, k6]
    generalize I.root (1 + -I.ext.fn "u" [t]) 2 * I.root (1 + I.ext.fn "u" [t]) 2 = s at *
    generalize I.fn .arccosh (I.ext.fn "u" [t])⁻¹ = Y
    generalize I.ext.bind _ _ _ = W
    field_simp
    try ring
  all_goals
    intros
    repeat' apply And.intro
    all_goals first | assumption | tauto | ring1

theorem rule37_nonconstant_thin_real {E : Ext ℝ} (hE : E.Admits HeadSem.real rule37_nonconstant.heads) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" rule37_nonconstant.conditions rule37_nonconstant.body [oneSubSquare] :=
  cutThin_arcsech_real (by decide) (readsDifferentiable_real (by simp [rule37_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule37_nonconstant.heads]) hE)
    (inverseHUV_read (.realWith E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rule37_nonconstant_v2fractional_real : CRule.HoldsFX rule37_nonconstant.heads rule37_nonconstant .real :=
  ⟨by simp [Supported, rule37_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rule37_nonconstant_thin_real hE).covers,
    rule37_nonconstant_by_parts (.realWith E) (CoshCalc.realWith E) (.real E) (.real E)
      (readsDerivative_real (by simp [rule37_nonconstant.heads]) hE) (readsDifferentiable_real (by simp [rule37_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule37_nonconstant.heads]) hE)
      (fun _ h => arcsech_offCut_real h) fun _ => evalF_cutAway _ _⟩⟩

/-- No interval is left out. -/
theorem rule37_nonconstant_offCutThin_real : rule37_nonconstant.OffCutThinReal rule37_nonconstant.heads := fun _ hE => rule37_nonconstant_thin_real hE

theorem rule37_nonconstant_v2fractional_complex : CRule.HoldsFX rule37_nonconstant.heads rule37_nonconstant .complex :=
  ⟨by simp [Supported, rule37_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE =>
    rule37_nonconstant_by_parts (.complexWith E) (CoshCalc.complexWith E) (.complex E) (.complex E)
      (readsDerivative_complex (by simp [rule37_nonconstant.heads]) hE) (readsDifferentiable_complex (by simp [rule37_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [rule37_nonconstant.heads]) hE)
      (fun env h => ⟨h, neg_one_add_ne_complex E _ (inverseHU_defined (f := .arccosh) (env := env) (v := env "x") (Laws.complexWith E) (by decide)
        (by rw [Function.update_eq_self]; exact (definedF_within _ (by decide)).1 h)).2.2⟩) fun _ => rfl⟩

/-- `listRule35` for a differentiable `u` that is constant on no interval, over ℝ off the points with `u² = 1`. -/
def listRule35_nonconstant : CRule := {listRule35 with
  id := listRule35.id ++ "_nonconstant"
  conditions := listRule35.conditions ++ innerConds (inverseUV .arccosh)
  offCutReal := [oneSubSquare]}

/-- The heads `listRule35_nonconstant` uses. -/
noncomputable def listRule35_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem listRule35_nonconstant_by_parts [CharZero 𝕜] (L : Laws I P) (hc' : CoshCalc I) (R : ReciprocalRoots I) (S : RootConjugate I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) (dn : ReadsNonconstant I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env listRule35_nonconstant.body ∧ -1 + (I.ext.fn "u" [env "x"])⁻¹ ≠ 0)
    (hV : ∀ env, evalF I P env F = evalF I P env listRule35_nonconstant.body) :
    AntiderivSharedHoldsF I P "x" listRule35_nonconstant.conditions F listRule35_nonconstant.result listRule35_nonconstant.integrals := by
  refine L.shared_two fun env hc t hF => ?_
  replace hc := L.of_conds hc
  have hS := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => inverseHU_defined (f := .arccosh) L (by decide) ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hF.self_of_nhds
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, -⟩ := innerConds_facts dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => inverseHUV_read L (by decide) (by decide) (by decide) env v hv)
  have m0 := (D.and hu).mono fun v hv => (⟨hv.1.hasDerivAt, hv.2⟩ : HasDerivAt (fun w => I.ext.fn "u" [w]) _ v ∧ _)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  obtain ⟨h, hW⟩ := hc'.arcsech_at R S m2 u0 hf hS.self_of_nhds
  have hR := (m0.and hS).mono fun v hv => (hc'.arcsech_at R S hv.1.1 hv.1.2.2.1 hv.1.2.2.2 hv.2).1.ratio
  have hφ : HasDerivAt (fun v => I.root (1 + -I.ext.fn "u" [v] ^ 2) 2 *
      (I.ext.fn "u" [v] * I.root (-1 + (I.ext.fn "u" [v])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [v])⁻¹) 2)⁻¹) 0 t :=
    (hasDerivAt_const t (1 : 𝕜)).congr_of_eventuallyEq hR
  have hR0 := hR.self_of_nhds
  obtain ⟨r1, r2, -⟩ := hc'.root _ hf
  have k5 := h.sq.1
  have k6 := h.root_sq
  have k7 := h.prod_ne
  have k8 := h.prod
  have k9 : ¬I.ext.fn "u" [t] * I.root (-1 + (I.ext.fn "u" [t])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [t])⁻¹) 2 = 0 := by rw [mul_assoc, ← k8]; exact k7
  have k10 : ¬I.ext.fn "u" [t] * I.root (1 + -I.ext.fn "u" [t] ^ 2) 2 = 0 := by rw [k6]; exact mul_ne_zero u0 k7
  simp only [listRule35_nonconstant, listRule35] at ht ⊢
  read_rule at ht ⊢
  have hA := (hW.const_mul (env "b")).const_add (env "a")
  have hψ := (hφ.const_mul (env "b")).congr_deriv (mul_zero _)
  simp only [neg_one_mul, one_mul]
  refine ⟨fun v => env "a" + env "b" * I.fn .arccosh (I.ext.fn "u" [v])⁻¹, fun v => env "b" * (I.root (1 + -I.ext.fn "u" [v] ^ 2) 2 * (I.ext.fn "u" [v] * I.root (-1 + (I.ext.fn "u" [v])⁻¹) 2 * I.root (1 + (I.ext.fn "u" [v])⁻¹) 2)⁻¹), _, fun v y z => ?_, hA, hψ, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    intros
    beta_reduce
    rw [hR0, k6]
    generalize I.root (1 + -I.ext.fn "u" [t]) 2 * I.root (1 + I.ext.fn "u" [t]) 2 = s at *
    generalize I.fn .arccosh (I.ext.fn "u" [t])⁻¹ = Y
    generalize I.ext.bind _ _ _ = W
    field_simp
    try ring
  all_goals
    intros
    repeat' apply And.intro
    all_goals first | assumption | tauto | ring1

theorem listRule35_nonconstant_thin_real {E : Ext ℝ} (hE : E.Admits HeadSem.real listRule35_nonconstant.heads) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" listRule35_nonconstant.conditions listRule35_nonconstant.body [oneSubSquare] :=
  cutThin_arcsech_real (by decide) (readsDifferentiable_real (by simp [listRule35_nonconstant.heads]) hE) (readsNonconstant_real (by simp [listRule35_nonconstant.heads]) hE)
    (inverseHUV_read (.realWith E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem listRule35_nonconstant_v2fractional_real : CRule.HoldsFX listRule35_nonconstant.heads listRule35_nonconstant .real :=
  ⟨by simp [Supported, listRule35_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(listRule35_nonconstant_thin_real hE).covers,
    listRule35_nonconstant_by_parts (.realWith E) (CoshCalc.realWith E) (.real E) (.real E)
      (readsDerivative_real (by simp [listRule35_nonconstant.heads]) hE) (readsDifferentiable_real (by simp [listRule35_nonconstant.heads]) hE) (readsNonconstant_real (by simp [listRule35_nonconstant.heads]) hE)
      (fun _ h => arcsech_offCut_real h) fun _ => evalF_cutAway _ _⟩⟩

/-- No interval is left out. -/
theorem listRule35_nonconstant_offCutThin_real : listRule35_nonconstant.OffCutThinReal listRule35_nonconstant.heads := fun _ hE => listRule35_nonconstant_thin_real hE

theorem listRule35_nonconstant_v2fractional_complex : CRule.HoldsFX listRule35_nonconstant.heads listRule35_nonconstant .complex :=
  ⟨by simp [Supported, listRule35_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE =>
    listRule35_nonconstant_by_parts (.complexWith E) (CoshCalc.complexWith E) (.complex E) (.complex E)
      (readsDerivative_complex (by simp [listRule35_nonconstant.heads]) hE) (readsDifferentiable_complex (by simp [listRule35_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [listRule35_nonconstant.heads]) hE)
      (fun env h => ⟨h, neg_one_add_ne_complex E _ (inverseHU_defined (f := .arccosh) (env := env) (v := env "x") (Laws.complexWith E) (by decide)
        (by rw [Function.update_eq_self]; exact (definedF_within _ (by decide)).1 h)).2.2⟩) fun _ => rfl⟩

end OSR.Rubi.S7_5_2
