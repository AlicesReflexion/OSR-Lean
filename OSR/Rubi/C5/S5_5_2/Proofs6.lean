module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_5_2.Stated3
public import OSR.Toolkit.InverseSecantFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionTwoIntegrals
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.2: integration by parts of the inverse secant of a function

`u` is differentiable and constant on no interval, `Toolkit/InverseSecantFunctions.lean`. -/

namespace OSR.Rubi.S5_5_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule19` for a differentiable `u` that is constant on no interval, off the points with `u² = 1` over ℝ
and off the branch cut of `√(u²)` over ℂ. -/
def rule19_nonconstant : CRule := {rule19 with
  id := rule19.id ++ "_nonconstant"
  conditions := rule19.conditions ++ innerConds (inverseU .arccos)
  offCutReal := [squareSubOne]
  offCutComplex := [squareU]}

noncomputable def rule19_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule19_nonconstant_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) (dn : ReadsNonconstant I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule19_nonconstant.body ∧
      (I.ext.fn "u" [env "x"] ≠ 0 → RootOK I (I.ext.fn "u" [env "x"] ^ 2) ∧ 1 - (I.ext.fn "u" [env "x"])⁻¹ ^ 2 ≠ 0))
    (hV : ∀ env, evalF I P env F = evalF I P env rule19_nonconstant.body) :
    AntiderivRecHoldsF I P "x" rule19_nonconstant.conditions F rule19_nonconstant.result rule19_nonconstant.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  replace hc := L.of_conds hc
  have hS := (hD _ ((L.read _ _).2.2 hF.self_of_nhds)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => inverseU_defined (f := .arccos) L (by decide) ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hF.self_of_nhds
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := innerConds_facts dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => inverseU_read L (by decide) (by decide) env v hv)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  obtain ⟨k0, z0⟩ := hS u0
  obtain ⟨s0, hW⟩ := ic.arccos_inverse_at m2 u0 hf z0
  have hφ := L.ratio_root_sq m2 k0
  have z1 : 1 - (I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(I.ext.fn "u" [t] ^ 2)⁻¹ := by rw [inv_pow, sub_eq_add_neg]
  have k1 : RootOK I (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) :=
    z1 ▸ ⟨ic.arcsin_root _ ((ic.arccos_iff _).1 hf), z0⟩
  obtain ⟨k2, k3⟩ := R.mul_ratio k0 k1
  have v0 : I.ext.fn "u" [t] ^ 2 + -1 * 1 = I.ext.fn "u" [t] ^ 2 + -1 := by ring
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬I.ext.fn "u" [t] * (I.root (I.ext.fn "u" [t] ^ 2) 2 * I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2) = 0 :=
    mul_ne_zero u0 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w6 := k2.1
  rw [z1] at hW
  simp only [rule19_nonconstant, rule19] at ht ⊢
  read_rule at ht ⊢
  have hA := (hasDerivAt_id' t).fun_mul hW
  have hψ : HasDerivAt (fun v => -1 * (I.ext.fn "u" [v] * (I.root (I.ext.fn "u" [v] ^ 2) 2)⁻¹)) 0 t := (hφ.const_mul (-1)).congr_deriv (mul_zero _)
  simp only [v0, k3]
  refine ⟨fun v => v * I.fn .arccos (I.ext.fn "u" [v])⁻¹, fun v => -1 * (I.ext.fn "u" [v] * (I.root (I.ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hψ, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    beta_reduce
    generalize I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2 = s at *
    generalize I.root (I.ext.fn "u" [t] ^ 2) 2 = q at *
    generalize I.fn .arccos (I.ext.fn "u" [t])⁻¹ = Y
    rw [← w2]
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rule19_nonconstant_thin_real {E : Ext ℝ} (hE : E.Admits HeadSem.real rule19_nonconstant.heads) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" rule19_nonconstant.conditions rule19_nonconstant.body [squareSubOne] :=
  cutThin_inverseU_real (f := .arccos) (by decide) (by decide) (readsDifferentiable_real (by simp [rule19_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule19_nonconstant.heads]) hE)
    (fun _ h => h) (inverseU_read (.realWith E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rule19_nonconstant_v2fractional_real : CRule.HoldsFX rule19_nonconstant.heads rule19_nonconstant .real :=
  ⟨by simp [Supported, rule19_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rule19_nonconstant_thin_real hE).covers,
    rule19_nonconstant_by_parts (.realWith E) (InvCalc.realWith E) (.real E)
      (readsDerivative_real (by simp [rule19_nonconstant.heads]) hE) (readsDifferentiable_real (by simp [rule19_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule19_nonconstant.heads]) hE)
      (fun _ h => inverseU_offCut_real h) fun _ => evalF_cutAway _ _⟩⟩

/-- No interval is left out. -/
theorem rule19_nonconstant_offCutThin_real : rule19_nonconstant.OffCutThinReal rule19_nonconstant.heads := fun _ hE => rule19_nonconstant_thin_real hE

/-- Off the branch cut of `√(u²)`. -/
theorem rule19_nonconstant_v2fractional_complex : CRule.HoldsFX rule19_nonconstant.heads rule19_nonconstant .complex :=
  ⟨by simp [Supported, rule19_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨cutThin_inverseU_complex (f := .arccos) (by decide) (by decide)
        (readsDifferentiable_complex (by simp [rule19_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [rule19_nonconstant.heads]) hE) (inverseU_read (.complexWith E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    rule19_nonconstant_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (readsDerivative_complex (by simp [rule19_nonconstant.heads]) hE) (readsDifferentiable_complex (by simp [rule19_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [rule19_nonconstant.heads]) hE)
      (fun _ h => inverseU_offCut_complex (f := .arccos) (by decide) (by decide) (fun _ h => h) h) fun _ => evalF_cutAway _ _⟩⟩

/-- `rule20` for a differentiable `u` that is constant on no interval, off the points with `u² = 1` over ℝ
and off the branch cut of `√(u²)` over ℂ. -/
def rule20_nonconstant : CRule := {rule20 with
  id := rule20.id ++ "_nonconstant"
  conditions := rule20.conditions ++ innerConds (inverseU .arcsin)
  offCutReal := [squareSubOne]
  offCutComplex := [squareU]}

noncomputable def rule20_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule20_nonconstant_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) (dn : ReadsNonconstant I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule20_nonconstant.body ∧
      (I.ext.fn "u" [env "x"] ≠ 0 → RootOK I (I.ext.fn "u" [env "x"] ^ 2) ∧ 1 - (I.ext.fn "u" [env "x"])⁻¹ ^ 2 ≠ 0))
    (hV : ∀ env, evalF I P env F = evalF I P env rule20_nonconstant.body) :
    AntiderivRecHoldsF I P "x" rule20_nonconstant.conditions F rule20_nonconstant.result rule20_nonconstant.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  replace hc := L.of_conds hc
  have hS := (hD _ ((L.read _ _).2.2 hF.self_of_nhds)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => inverseU_defined (f := .arcsin) L (by decide) ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hF.self_of_nhds
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := innerConds_facts dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => inverseU_read L (by decide) (by decide) env v hv)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  obtain ⟨k0, z0⟩ := hS u0
  obtain ⟨s0, hW⟩ := ic.arcsin_inverse_at m2 u0 hf z0
  have hφ := L.ratio_root_sq m2 k0
  have z1 : 1 - (I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(I.ext.fn "u" [t] ^ 2)⁻¹ := by rw [inv_pow, sub_eq_add_neg]
  have k1 : RootOK I (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) :=
    z1 ▸ ⟨ic.arcsin_root _ hf, z0⟩
  obtain ⟨k2, k3⟩ := R.mul_ratio k0 k1
  have v0 : I.ext.fn "u" [t] ^ 2 + -1 * 1 = I.ext.fn "u" [t] ^ 2 + -1 := by ring
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬I.ext.fn "u" [t] * (I.root (I.ext.fn "u" [t] ^ 2) 2 * I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2) = 0 :=
    mul_ne_zero u0 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w6 := k2.1
  rw [z1] at hW
  simp only [rule20_nonconstant, rule20] at ht ⊢
  read_rule at ht ⊢
  have hA := (hasDerivAt_id' t).fun_mul hW
  have hψ : HasDerivAt (fun v => (I.ext.fn "u" [v] * (I.root (I.ext.fn "u" [v] ^ 2) 2)⁻¹)) 0 t := hφ
  simp only [v0, k3]
  refine ⟨fun v => v * I.fn .arcsin (I.ext.fn "u" [v])⁻¹, fun v => (I.ext.fn "u" [v] * (I.root (I.ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hψ, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    beta_reduce
    generalize I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2 = s at *
    generalize I.root (I.ext.fn "u" [t] ^ 2) 2 = q at *
    generalize I.fn .arcsin (I.ext.fn "u" [t])⁻¹ = Y
    rw [← w2]
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rule20_nonconstant_thin_real {E : Ext ℝ} (hE : E.Admits HeadSem.real rule20_nonconstant.heads) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" rule20_nonconstant.conditions rule20_nonconstant.body [squareSubOne] :=
  cutThin_inverseU_real (f := .arcsin) (by decide) (by decide) (readsDifferentiable_real (by simp [rule20_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule20_nonconstant.heads]) hE)
    (fun _ h => h) (inverseU_read (.realWith E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rule20_nonconstant_v2fractional_real : CRule.HoldsFX rule20_nonconstant.heads rule20_nonconstant .real :=
  ⟨by simp [Supported, rule20_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rule20_nonconstant_thin_real hE).covers,
    rule20_nonconstant_by_parts (.realWith E) (InvCalc.realWith E) (.real E)
      (readsDerivative_real (by simp [rule20_nonconstant.heads]) hE) (readsDifferentiable_real (by simp [rule20_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule20_nonconstant.heads]) hE)
      (fun _ h => inverseU_offCut_real h) fun _ => evalF_cutAway _ _⟩⟩

/-- No interval is left out. -/
theorem rule20_nonconstant_offCutThin_real : rule20_nonconstant.OffCutThinReal rule20_nonconstant.heads := fun _ hE => rule20_nonconstant_thin_real hE

/-- Off the branch cut of `√(u²)`. -/
theorem rule20_nonconstant_v2fractional_complex : CRule.HoldsFX rule20_nonconstant.heads rule20_nonconstant .complex :=
  ⟨by simp [Supported, rule20_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨cutThin_inverseU_complex (f := .arcsin) (by decide) (by decide)
        (readsDifferentiable_complex (by simp [rule20_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [rule20_nonconstant.heads]) hE) (inverseU_read (.complexWith E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    rule20_nonconstant_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (readsDerivative_complex (by simp [rule20_nonconstant.heads]) hE) (readsDifferentiable_complex (by simp [rule20_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [rule20_nonconstant.heads]) hE)
      (fun _ h => inverseU_offCut_complex (f := .arcsin) (by decide) (by decide) (fun _ h => h) h) fun _ => evalF_cutAway _ _⟩⟩

/-- `rule21` for a differentiable `u` that is constant on no interval, off the points with `u² = 1` over ℝ
and off the branch cut of `√(u²)` over ℂ. -/
def rule21_nonconstant : CRule := {rule21 with
  id := rule21.id ++ "_nonconstant"
  conditions := rule21.conditions ++ innerConds (inverseU .arccos)
  offCutReal := [squareSubOne]
  offCutComplex := [squareU]}

noncomputable def rule21_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule21_nonconstant_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) (dn : ReadsNonconstant I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule21_nonconstant.body ∧
      (I.ext.fn "u" [env "x"] ≠ 0 → RootOK I (I.ext.fn "u" [env "x"] ^ 2) ∧ 1 - (I.ext.fn "u" [env "x"])⁻¹ ^ 2 ≠ 0))
    (hV : ∀ env, evalF I P env F = evalF I P env rule21_nonconstant.body) :
    AntiderivRecHoldsF I P "x" rule21_nonconstant.conditions F rule21_nonconstant.result rule21_nonconstant.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  replace hc := L.of_conds hc
  have hS := (hD _ ((L.read _ _).2.2 hF.self_of_nhds)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => inverseU_defined (f := .arccos) L (by decide) ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hF.self_of_nhds
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := innerConds_facts dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => inverseU_read L (by decide) (by decide) env v hv)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  obtain ⟨k0, z0⟩ := hS u0
  obtain ⟨s0, hW⟩ := ic.arccos_inverse_at m2 u0 hf z0
  have hφ := L.ratio_root_sq m2 k0
  have z1 : 1 - (I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(I.ext.fn "u" [t] ^ 2)⁻¹ := by rw [inv_pow, sub_eq_add_neg]
  have k1 : RootOK I (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) :=
    z1 ▸ ⟨ic.arcsin_root _ ((ic.arccos_iff _).1 hf), z0⟩
  obtain ⟨k2, k3⟩ := R.mul_ratio k0 k1
  have v0 : I.ext.fn "u" [t] ^ 2 + -1 * 1 = I.ext.fn "u" [t] ^ 2 + -1 := by ring
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬I.ext.fn "u" [t] * (I.root (I.ext.fn "u" [t] ^ 2) 2 * I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2) = 0 :=
    mul_ne_zero u0 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w6 := k2.1
  rw [z1] at hW
  simp only [rule21_nonconstant, rule21] at ht ⊢
  read_rule at ht ⊢
  have hU : P.powDefined (env "c" + env "d" * t) (env "m") := by tauto
  obtain ⟨m0, d0⟩ : env "m" + 1 ≠ 0 ∧ env "d" ≠ 0 := by
    have h1 := hc _ List.mem_cons_self
    have h2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [CondF, evalF, Int.cast_neg, Int.cast_one, Int.cast_zero, ne_eq] at h1 h2
    exact ⟨h1.2.2, h2.2.2⟩
  obtain ⟨d1, e1⟩ := L.pow_succ_exponent hU
  have dU : HasDerivAt (fun v => env "c" + env "d" * v) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have q6 : ¬env "d" * (env "m" + 1) = 0 := mul_ne_zero d0 m0
  have q7 : ¬env "d" * (env "m" + 1) * I.root (I.ext.fn "u" [t] ^ 2) 2 = 0 := mul_ne_zero q6 w0
  have hA := ((L.deriv_pow dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (env "d" * (env "m" + 1))⁻¹
  have hψ : HasDerivAt (fun v => -1 * env "b" * (env "d" * (env "m" + 1))⁻¹ * (I.ext.fn "u" [v] * (I.root (I.ext.fn "u" [v] ^ 2) 2)⁻¹)) 0 t := (hφ.const_mul (-1 * env "b" * (env "d" * (env "m" + 1))⁻¹)).congr_deriv (mul_zero _)
  simp only [v0, k3]
  refine ⟨fun v => P.pow (env "c" + env "d" * v) (env "m" + 1) * (env "a" + env "b" * I.fn .arccos (I.ext.fn "u" [v])⁻¹) * (env "d" * (env "m" + 1))⁻¹, fun v => -1 * env "b" * (env "d" * (env "m" + 1))⁻¹ * (I.ext.fn "u" [v] * (I.root (I.ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hψ, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    beta_reduce
    rw [show env "m" + 1 + -1 = env "m" by ring, e1]
    generalize P.pow (env "c" + env "d" * t) (env "m") = X
    generalize env "c" + env "d" * t = Z
    generalize env "m" + 1 = p at *
    generalize I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2 = s at *
    generalize I.root (I.ext.fn "u" [t] ^ 2) 2 = q at *
    generalize I.fn .arccos (I.ext.fn "u" [t])⁻¹ = Y
    rw [← w2]
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rule21_nonconstant_thin_real {E : Ext ℝ} (hE : E.Admits HeadSem.real rule21_nonconstant.heads) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" rule21_nonconstant.conditions rule21_nonconstant.body [squareSubOne] :=
  cutThin_inverseU_real (f := .arccos) (by decide) (by decide) (readsDifferentiable_real (by simp [rule21_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule21_nonconstant.heads]) hE)
    (fun _ h => h) (inverseU_read (.realWith E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rule21_nonconstant_v2fractional_real : CRule.HoldsFX rule21_nonconstant.heads rule21_nonconstant .real :=
  ⟨by simp [Supported, rule21_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rule21_nonconstant_thin_real hE).covers,
    rule21_nonconstant_by_parts (.realWith E) (InvCalc.realWith E) (.real E)
      (readsDerivative_real (by simp [rule21_nonconstant.heads]) hE) (readsDifferentiable_real (by simp [rule21_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule21_nonconstant.heads]) hE)
      (fun _ h => inverseU_offCut_real h) fun _ => evalF_cutAway _ _⟩⟩

/-- No interval is left out. -/
theorem rule21_nonconstant_offCutThin_real : rule21_nonconstant.OffCutThinReal rule21_nonconstant.heads := fun _ hE => rule21_nonconstant_thin_real hE

/-- Off the branch cut of `√(u²)`. -/
theorem rule21_nonconstant_v2fractional_complex : CRule.HoldsFX rule21_nonconstant.heads rule21_nonconstant .complex :=
  ⟨by simp [Supported, rule21_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨cutThin_inverseU_complex (f := .arccos) (by decide) (by decide)
        (readsDifferentiable_complex (by simp [rule21_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [rule21_nonconstant.heads]) hE) (inverseU_read (.complexWith E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    rule21_nonconstant_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (readsDerivative_complex (by simp [rule21_nonconstant.heads]) hE) (readsDifferentiable_complex (by simp [rule21_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [rule21_nonconstant.heads]) hE)
      (fun _ h => inverseU_offCut_complex (f := .arccos) (by decide) (by decide) (fun _ h => h) h) fun _ => evalF_cutAway _ _⟩⟩

/-- `rule22` for a differentiable `u` that is constant on no interval, off the points with `u² = 1` over ℝ
and off the branch cut of `√(u²)` over ℂ. -/
def rule22_nonconstant : CRule := {rule22 with
  id := rule22.id ++ "_nonconstant"
  conditions := rule22.conditions ++ innerConds (inverseU .arcsin)
  offCutReal := [squareSubOne]
  offCutComplex := [squareU]}

noncomputable def rule22_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule22_nonconstant_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) (dn : ReadsNonconstant I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule22_nonconstant.body ∧
      (I.ext.fn "u" [env "x"] ≠ 0 → RootOK I (I.ext.fn "u" [env "x"] ^ 2) ∧ 1 - (I.ext.fn "u" [env "x"])⁻¹ ^ 2 ≠ 0))
    (hV : ∀ env, evalF I P env F = evalF I P env rule22_nonconstant.body) :
    AntiderivRecHoldsF I P "x" rule22_nonconstant.conditions F rule22_nonconstant.result rule22_nonconstant.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  replace hc := L.of_conds hc
  have hS := (hD _ ((L.read _ _).2.2 hF.self_of_nhds)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => inverseU_defined (f := .arcsin) L (by decide) ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hF.self_of_nhds
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := innerConds_facts dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => inverseU_read L (by decide) (by decide) env v hv)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  obtain ⟨k0, z0⟩ := hS u0
  obtain ⟨s0, hW⟩ := ic.arcsin_inverse_at m2 u0 hf z0
  have hφ := L.ratio_root_sq m2 k0
  have z1 : 1 - (I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(I.ext.fn "u" [t] ^ 2)⁻¹ := by rw [inv_pow, sub_eq_add_neg]
  have k1 : RootOK I (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) :=
    z1 ▸ ⟨ic.arcsin_root _ hf, z0⟩
  obtain ⟨k2, k3⟩ := R.mul_ratio k0 k1
  have v0 : I.ext.fn "u" [t] ^ 2 + -1 * 1 = I.ext.fn "u" [t] ^ 2 + -1 := by ring
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬I.ext.fn "u" [t] * (I.root (I.ext.fn "u" [t] ^ 2) 2 * I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2) = 0 :=
    mul_ne_zero u0 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w6 := k2.1
  rw [z1] at hW
  simp only [rule22_nonconstant, rule22] at ht ⊢
  read_rule at ht ⊢
  have hU : P.powDefined (env "c" + env "d" * t) (env "m") := by tauto
  obtain ⟨m0, d0⟩ : env "m" + 1 ≠ 0 ∧ env "d" ≠ 0 := by
    have h1 := hc _ List.mem_cons_self
    have h2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [CondF, evalF, Int.cast_neg, Int.cast_one, Int.cast_zero, ne_eq] at h1 h2
    exact ⟨h1.2.2, h2.2.2⟩
  obtain ⟨d1, e1⟩ := L.pow_succ_exponent hU
  have dU : HasDerivAt (fun v => env "c" + env "d" * v) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have q6 : ¬env "d" * (env "m" + 1) = 0 := mul_ne_zero d0 m0
  have q7 : ¬env "d" * (env "m" + 1) * I.root (I.ext.fn "u" [t] ^ 2) 2 = 0 := mul_ne_zero q6 w0
  have hA := ((L.deriv_pow dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (env "d" * (env "m" + 1))⁻¹
  have hψ : HasDerivAt (fun v => env "b" * (env "d" * (env "m" + 1))⁻¹ * (I.ext.fn "u" [v] * (I.root (I.ext.fn "u" [v] ^ 2) 2)⁻¹)) 0 t := (hφ.const_mul (env "b" * (env "d" * (env "m" + 1))⁻¹)).congr_deriv (mul_zero _)
  simp only [v0, k3]
  refine ⟨fun v => P.pow (env "c" + env "d" * v) (env "m" + 1) * (env "a" + env "b" * I.fn .arcsin (I.ext.fn "u" [v])⁻¹) * (env "d" * (env "m" + 1))⁻¹, fun v => env "b" * (env "d" * (env "m" + 1))⁻¹ * (I.ext.fn "u" [v] * (I.root (I.ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hψ, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    beta_reduce
    rw [show env "m" + 1 + -1 = env "m" by ring, e1]
    generalize P.pow (env "c" + env "d" * t) (env "m") = X
    generalize env "c" + env "d" * t = Z
    generalize env "m" + 1 = p at *
    generalize I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2 = s at *
    generalize I.root (I.ext.fn "u" [t] ^ 2) 2 = q at *
    generalize I.fn .arcsin (I.ext.fn "u" [t])⁻¹ = Y
    rw [← w2]
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rule22_nonconstant_thin_real {E : Ext ℝ} (hE : E.Admits HeadSem.real rule22_nonconstant.heads) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" rule22_nonconstant.conditions rule22_nonconstant.body [squareSubOne] :=
  cutThin_inverseU_real (f := .arcsin) (by decide) (by decide) (readsDifferentiable_real (by simp [rule22_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule22_nonconstant.heads]) hE)
    (fun _ h => h) (inverseU_read (.realWith E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rule22_nonconstant_v2fractional_real : CRule.HoldsFX rule22_nonconstant.heads rule22_nonconstant .real :=
  ⟨by simp [Supported, rule22_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rule22_nonconstant_thin_real hE).covers,
    rule22_nonconstant_by_parts (.realWith E) (InvCalc.realWith E) (.real E)
      (readsDerivative_real (by simp [rule22_nonconstant.heads]) hE) (readsDifferentiable_real (by simp [rule22_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule22_nonconstant.heads]) hE)
      (fun _ h => inverseU_offCut_real h) fun _ => evalF_cutAway _ _⟩⟩

/-- No interval is left out. -/
theorem rule22_nonconstant_offCutThin_real : rule22_nonconstant.OffCutThinReal rule22_nonconstant.heads := fun _ hE => rule22_nonconstant_thin_real hE

/-- Off the branch cut of `√(u²)`. -/
theorem rule22_nonconstant_v2fractional_complex : CRule.HoldsFX rule22_nonconstant.heads rule22_nonconstant .complex :=
  ⟨by simp [Supported, rule22_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨cutThin_inverseU_complex (f := .arcsin) (by decide) (by decide)
        (readsDifferentiable_complex (by simp [rule22_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [rule22_nonconstant.heads]) hE) (inverseU_read (.complexWith E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    rule22_nonconstant_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (readsDerivative_complex (by simp [rule22_nonconstant.heads]) hE) (readsDifferentiable_complex (by simp [rule22_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [rule22_nonconstant.heads]) hE)
      (fun _ h => inverseU_offCut_complex (f := .arcsin) (by decide) (by decide) (fun _ h => h) h) fun _ => evalF_cutAway _ _⟩⟩


end

end OSR.Rubi.S5_5_2
