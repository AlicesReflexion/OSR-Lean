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

/-! # Rubi section 7.5.2: integration by parts of the inverse hyperbolic cosecant of a function -/

namespace OSR.Rubi.S7_5_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule34` for a differentiable `u` that is constant on no interval, off the branch cut of `√(-u²)` over ℂ. -/
def rule34_nonconstant : CRule := {rule34 with
  id := rule34.id ++ "_nonconstant"
  conditions := rule34.conditions ++ innerConds (inverseU .arcsinh)
  offCutComplex := [negSquareU]}

/-- The heads `rule34_nonconstant` uses. -/
noncomputable def rule34_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule34_nonconstant_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) (dn : ReadsNonconstant I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule34_nonconstant.body ∧ RootOK I (-1 * I.ext.fn "u" [env "x"] ^ 2))
    (hV : ∀ env, evalF I P env F = evalF I P env rule34_nonconstant.body) :
    AntiderivRecHoldsF I P "x" rule34_nonconstant.conditions F rule34_nonconstant.result rule34_nonconstant.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  replace hc := L.of_conds hc
  have hS := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => inverseHU_defined (f := .arcsinh) L (by decide) ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hF.self_of_nhds
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, -⟩ := innerConds_facts dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => inverseHU_read L (by decide) (by decide) env v hv)
  have m0 := (D.and hu).mono fun v hv => (⟨hv.1.hasDerivAt, hv.2⟩ : HasDerivAt (fun w => I.ext.fn "u" [w]) _ v ∧ _)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  have k0 := hS.self_of_nhds
  have hφ := L.ratio_root_neg_sq m2 k0
  obtain ⟨s1, s2⟩ := ic.arcsinh_root _ hf
  have hW : HasDerivAt (fun v => I.fn .arcsinh (I.ext.fn "u" [v])⁻¹) _ t := (ic.arcsinh _ hf).comp t (m2.fun_inv u0)
  have z1 : 1 + (I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹ := by
    field_simp
  rw [z1] at s1 s2 hW
  obtain ⟨k2, k3⟩ := R.mul_ratio k0 ⟨s1, s2⟩
  have v0 : -1 + -1 * I.ext.fn "u" [t] ^ 2 = -1 * I.ext.fn "u" [t] ^ 2 + -1 := by ring
  have w0 := R.ne _ k0
  have w1 := R.ne _ ⟨s1, s2⟩
  have w2 := R.sq _ k0
  have w3 : ¬I.ext.fn "u" [t] * (I.root (-1 * I.ext.fn "u" [t] ^ 2) 2 * I.root (1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹) 2) = 0 := mul_ne_zero u0 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w6 := k2.1
  simp only [rule34_nonconstant, rule34] at ht ⊢
  read_rule at ht ⊢
  have hA := (hasDerivAt_id' t).fun_mul hW
  have hψ := (hφ.const_mul (-1)).congr_deriv (mul_zero _)
  simp only [one_mul, v0, k3]
  refine ⟨fun v => v * I.fn .arcsinh (I.ext.fn "u" [v])⁻¹, fun v => -1 * (I.ext.fn "u" [v] * (I.root (-1 * I.ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hψ, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    beta_reduce
    generalize I.root (1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹) 2 = s at *
    generalize I.root (-1 * I.ext.fn "u" [t] ^ 2) 2 = q at *
    generalize I.fn .arcsinh (I.ext.fn "u" [t])⁻¹ = Y
    generalize I.ext.bind _ _ _ = W
    have w5 : I.ext.fn "u" [t] ^ 2 = -q ^ 2 := by linear_combination w2
    generalize I.ext.fn "u" [t] = u at *
    field_simp
    try simp only [w5]
    try ring
  all_goals
    repeat' apply And.intro
    all_goals first | assumption | tauto | ring1

/-- Off the branch cut of `√(-u²)`. -/
theorem rule34_nonconstant_v2fractional_complex : CRule.HoldsFX rule34_nonconstant.heads rule34_nonconstant .complex :=
  ⟨by simp [Supported, rule34_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨cutThin_arccsch_complex (by decide)
        (readsDifferentiable_complex (by simp [rule34_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [rule34_nonconstant.heads]) hE) (inverseHU_read (.complexWith E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    rule34_nonconstant_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (readsDerivative_complex (by simp [rule34_nonconstant.heads]) hE) (readsDifferentiable_complex (by simp [rule34_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [rule34_nonconstant.heads]) hE)
      (fun _ h => arccsch_offCut_complex h) fun _ => evalF_cutAway _ _⟩⟩

/-- `rule36` for a differentiable `u` that is constant on no interval, off the branch cut of `√(-u²)` over ℂ. -/
def rule36_nonconstant : CRule := {rule36 with
  id := rule36.id ++ "_nonconstant"
  conditions := rule36.conditions ++ innerConds (inverseU .arcsinh)
  offCutComplex := [negSquareU]}

/-- The heads `rule36_nonconstant` uses. -/
noncomputable def rule36_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule36_nonconstant_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) (dn : ReadsNonconstant I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule36_nonconstant.body ∧ RootOK I (-1 * I.ext.fn "u" [env "x"] ^ 2))
    (hV : ∀ env, evalF I P env F = evalF I P env rule36_nonconstant.body) :
    AntiderivRecHoldsF I P "x" rule36_nonconstant.conditions F rule36_nonconstant.result rule36_nonconstant.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  replace hc := L.of_conds hc
  have hS := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => inverseHU_defined (f := .arcsinh) L (by decide) ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hF.self_of_nhds
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, -⟩ := innerConds_facts dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => inverseHU_read L (by decide) (by decide) env v hv)
  have m0 := (D.and hu).mono fun v hv => (⟨hv.1.hasDerivAt, hv.2⟩ : HasDerivAt (fun w => I.ext.fn "u" [w]) _ v ∧ _)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  have k0 := hS.self_of_nhds
  have hφ := L.ratio_root_neg_sq m2 k0
  obtain ⟨s1, s2⟩ := ic.arcsinh_root _ hf
  have hW : HasDerivAt (fun v => I.fn .arcsinh (I.ext.fn "u" [v])⁻¹) _ t := (ic.arcsinh _ hf).comp t (m2.fun_inv u0)
  have z1 : 1 + (I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹ := by
    field_simp
  rw [z1] at s1 s2 hW
  obtain ⟨k2, k3⟩ := R.mul_ratio k0 ⟨s1, s2⟩
  have v0 : -1 + -1 * I.ext.fn "u" [t] ^ 2 = -1 * I.ext.fn "u" [t] ^ 2 + -1 := by ring
  have w0 := R.ne _ k0
  have w1 := R.ne _ ⟨s1, s2⟩
  have w2 := R.sq _ k0
  have w3 : ¬I.ext.fn "u" [t] * (I.root (-1 * I.ext.fn "u" [t] ^ 2) 2 * I.root (1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹) 2) = 0 := mul_ne_zero u0 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w6 := k2.1
  simp only [rule36_nonconstant, rule36] at ht ⊢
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
  have q7 : ¬env "d" * (env "m" + 1) * I.root (-1 * I.ext.fn "u" [t] ^ 2) 2 = 0 := mul_ne_zero q6 w0
  have hA := ((L.deriv_pow dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (env "d" * (env "m" + 1))⁻¹
  have hψ := (hφ.const_mul (-1 * env "b" * (env "d" * (env "m" + 1))⁻¹)).congr_deriv (mul_zero _)
  simp only [one_mul, v0, k3]
  refine ⟨fun v => P.pow (env "c" + env "d" * v) (env "m" + 1) * (env "a" + env "b" * I.fn .arcsinh (I.ext.fn "u" [v])⁻¹) * (env "d" * (env "m" + 1))⁻¹, fun v => -1 * env "b" * (env "d" * (env "m" + 1))⁻¹ * (I.ext.fn "u" [v] * (I.root (-1 * I.ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hψ, ?_, ?_, ?_⟩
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
    generalize I.root (1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹) 2 = s at *
    generalize I.root (-1 * I.ext.fn "u" [t] ^ 2) 2 = q at *
    generalize I.fn .arcsinh (I.ext.fn "u" [t])⁻¹ = Y
    generalize I.ext.bind _ _ _ = W
    have w5 : I.ext.fn "u" [t] ^ 2 = -q ^ 2 := by linear_combination w2
    generalize I.ext.fn "u" [t] = u at *
    field_simp
    try simp only [w5]
    try ring
  all_goals
    repeat' apply And.intro
    all_goals first | assumption | tauto | ring1

/-- Off the branch cut of `√(-u²)`. -/
theorem rule36_nonconstant_v2fractional_complex : CRule.HoldsFX rule36_nonconstant.heads rule36_nonconstant .complex :=
  ⟨by simp [Supported, rule36_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨cutThin_arccsch_complex (by decide)
        (readsDifferentiable_complex (by simp [rule36_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [rule36_nonconstant.heads]) hE) (inverseHU_read (.complexWith E) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    rule36_nonconstant_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (readsDerivative_complex (by simp [rule36_nonconstant.heads]) hE) (readsDifferentiable_complex (by simp [rule36_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [rule36_nonconstant.heads]) hE)
      (fun _ h => arccsch_offCut_complex h) fun _ => evalF_cutAway _ _⟩⟩

/-- `rule38` for a differentiable `u` that is constant on no interval, off the branch cut of `√(-u²)` over ℂ. -/
def rule38_nonconstant : CRule := {rule38 with
  id := rule38.id ++ "_nonconstant"
  conditions := rule38.conditions ++ innerConds (inverseUV .arcsinh)
  offCutComplex := [negSquareU]}

/-- The heads `rule38_nonconstant` uses. -/
noncomputable def rule38_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule38_nonconstant_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) (dn : ReadsNonconstant I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule38_nonconstant.body ∧ RootOK I (-1 * I.ext.fn "u" [env "x"] ^ 2))
    (hV : ∀ env, evalF I P env F = evalF I P env rule38_nonconstant.body) :
    AntiderivSharedHoldsF I P "x" rule38_nonconstant.conditions F rule38_nonconstant.result rule38_nonconstant.integrals := by
  refine L.shared_two fun env hc t hF => ?_
  replace hc := L.of_conds hc
  have hS := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => inverseHU_defined (f := .arcsinh) L (by decide) ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hF.self_of_nhds
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, -⟩ := innerConds_facts dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => inverseHUV_read L (by decide) (by decide) (by decide) env v hv)
  have m0 := (D.and hu).mono fun v hv => (⟨hv.1.hasDerivAt, hv.2⟩ : HasDerivAt (fun w => I.ext.fn "u" [w]) _ v ∧ _)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  have k0 := hS.self_of_nhds
  have hφ := L.ratio_root_neg_sq m2 k0
  obtain ⟨s1, s2⟩ := ic.arcsinh_root _ hf
  have hW : HasDerivAt (fun v => I.fn .arcsinh (I.ext.fn "u" [v])⁻¹) _ t := (ic.arcsinh _ hf).comp t (m2.fun_inv u0)
  have z1 : 1 + (I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹ := by
    field_simp
  rw [z1] at s1 s2 hW
  obtain ⟨k2, k3⟩ := R.mul_ratio k0 ⟨s1, s2⟩
  have v0 : -1 + -1 * I.ext.fn "u" [t] ^ 2 = -1 * I.ext.fn "u" [t] ^ 2 + -1 := by ring
  have w0 := R.ne _ k0
  have w1 := R.ne _ ⟨s1, s2⟩
  have w2 := R.sq _ k0
  have w3 : ¬I.ext.fn "u" [t] * (I.root (-1 * I.ext.fn "u" [t] ^ 2) 2 * I.root (1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹) 2) = 0 := mul_ne_zero u0 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w6 := k2.1
  simp only [rule38_nonconstant, rule38] at ht ⊢
  read_rule at ht ⊢
  have hA := (hW.const_mul (env "b")).const_add (env "a")
  have hψ := (hφ.const_mul (-1 * env "b")).congr_deriv (mul_zero _)
  simp only [one_mul, v0, k3]
  refine ⟨fun v => env "a" + env "b" * I.fn .arcsinh (I.ext.fn "u" [v])⁻¹, fun v => -1 * env "b" * (I.ext.fn "u" [v] * (I.root (-1 * I.ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v y z => ?_, hA, hψ, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    intros
    beta_reduce
    generalize I.root (1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹) 2 = s at *
    generalize I.root (-1 * I.ext.fn "u" [t] ^ 2) 2 = q at *
    generalize I.fn .arcsinh (I.ext.fn "u" [t])⁻¹ = Y
    generalize I.ext.bind _ _ _ = W
    have w5 : I.ext.fn "u" [t] ^ 2 = -q ^ 2 := by linear_combination w2
    generalize I.ext.fn "u" [t] = u at *
    field_simp
    try simp only [w5]
    try ring
  all_goals
    intros
    repeat' apply And.intro
    all_goals first | assumption | tauto | ring1

/-- Off the branch cut of `√(-u²)`. -/
theorem rule38_nonconstant_v2fractional_complex : CRule.HoldsFX rule38_nonconstant.heads rule38_nonconstant .complex :=
  ⟨by simp [Supported, rule38_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨cutThin_arccsch_complex (by decide)
        (readsDifferentiable_complex (by simp [rule38_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [rule38_nonconstant.heads]) hE) (inverseHUV_read (.complexWith E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    rule38_nonconstant_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (readsDerivative_complex (by simp [rule38_nonconstant.heads]) hE) (readsDifferentiable_complex (by simp [rule38_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [rule38_nonconstant.heads]) hE)
      (fun _ h => arccsch_offCut_complex h) fun _ => evalF_cutAway _ _⟩⟩

/-- `listRule36` for a differentiable `u` that is constant on no interval, off the branch cut of `√(-u²)` over ℂ. -/
def listRule36_nonconstant : CRule := {listRule36 with
  id := listRule36.id ++ "_nonconstant"
  conditions := listRule36.conditions ++ innerConds (inverseUV .arcsinh)
  offCutComplex := [negSquareU]}

/-- The heads `listRule36_nonconstant` uses. -/
noncomputable def listRule36_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem listRule36_nonconstant_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) (dn : ReadsNonconstant I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env listRule36_nonconstant.body ∧ RootOK I (-1 * I.ext.fn "u" [env "x"] ^ 2))
    (hV : ∀ env, evalF I P env F = evalF I P env listRule36_nonconstant.body) :
    AntiderivSharedHoldsF I P "x" listRule36_nonconstant.conditions F listRule36_nonconstant.result listRule36_nonconstant.integrals := by
  refine L.shared_two fun env hc t hF => ?_
  replace hc := L.of_conds hc
  have hS := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => inverseHU_defined (f := .arcsinh) L (by decide) ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hF.self_of_nhds
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, -⟩ := innerConds_facts dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => inverseHUV_read L (by decide) (by decide) (by decide) env v hv)
  have m0 := (D.and hu).mono fun v hv => (⟨hv.1.hasDerivAt, hv.2⟩ : HasDerivAt (fun w => I.ext.fn "u" [w]) _ v ∧ _)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  have k0 := hS.self_of_nhds
  have hφ := L.ratio_root_neg_sq m2 k0
  obtain ⟨s1, s2⟩ := ic.arcsinh_root _ hf
  have hW : HasDerivAt (fun v => I.fn .arcsinh (I.ext.fn "u" [v])⁻¹) _ t := (ic.arcsinh _ hf).comp t (m2.fun_inv u0)
  have z1 : 1 + (I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹ := by
    field_simp
  rw [z1] at s1 s2 hW
  obtain ⟨k2, k3⟩ := R.mul_ratio k0 ⟨s1, s2⟩
  have v0 : -1 + -1 * I.ext.fn "u" [t] ^ 2 = -1 * I.ext.fn "u" [t] ^ 2 + -1 := by ring
  have w0 := R.ne _ k0
  have w1 := R.ne _ ⟨s1, s2⟩
  have w2 := R.sq _ k0
  have w3 : ¬I.ext.fn "u" [t] * (I.root (-1 * I.ext.fn "u" [t] ^ 2) 2 * I.root (1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹) 2) = 0 := mul_ne_zero u0 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w6 := k2.1
  simp only [listRule36_nonconstant, listRule36] at ht ⊢
  read_rule at ht ⊢
  have hA := (hW.const_mul (env "b")).const_add (env "a")
  have hψ := (hφ.const_mul (-1 * env "b")).congr_deriv (mul_zero _)
  simp only [one_mul, v0, k3]
  refine ⟨fun v => env "a" + env "b" * I.fn .arcsinh (I.ext.fn "u" [v])⁻¹, fun v => -1 * env "b" * (I.ext.fn "u" [v] * (I.root (-1 * I.ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v y z => ?_, hA, hψ, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    intros
    beta_reduce
    generalize I.root (1 + -(-1 * I.ext.fn "u" [t] ^ 2)⁻¹) 2 = s at *
    generalize I.root (-1 * I.ext.fn "u" [t] ^ 2) 2 = q at *
    generalize I.fn .arcsinh (I.ext.fn "u" [t])⁻¹ = Y
    generalize I.ext.bind _ _ _ = W
    have w5 : I.ext.fn "u" [t] ^ 2 = -q ^ 2 := by linear_combination w2
    generalize I.ext.fn "u" [t] = u at *
    field_simp
    try simp only [w5]
    try ring
  all_goals
    intros
    repeat' apply And.intro
    all_goals first | assumption | tauto | ring1

/-- Off the branch cut of `√(-u²)`. -/
theorem listRule36_nonconstant_v2fractional_complex : CRule.HoldsFX listRule36_nonconstant.heads listRule36_nonconstant .complex :=
  ⟨by simp [Supported, listRule36_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨cutThin_arccsch_complex (by decide)
        (readsDifferentiable_complex (by simp [listRule36_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [listRule36_nonconstant.heads]) hE) (inverseHUV_read (.complexWith E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    listRule36_nonconstant_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (readsDerivative_complex (by simp [listRule36_nonconstant.heads]) hE) (readsDifferentiable_complex (by simp [listRule36_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [listRule36_nonconstant.heads]) hE)
      (fun _ h => arccsch_offCut_complex h) fun _ => evalF_cutAway _ _⟩⟩

/-- `√(1 + 1/y²) = √(1 + y²)/√(y²)` over ℝ. -/
theorem arccsch_root_real (E : Ext ℝ) (y : ℝ) (h : y ≠ 0) : (Interp.real.withExt E).root (1 + y⁻¹ ^ 2) 2 =
    (Interp.real.withExt E).root (1 + y ^ 2) 2 * ((Interp.real.withExt E).root (y ^ 2) 2)⁻¹ := by
  change √(1 + y⁻¹ ^ 2) = √(1 + y ^ 2) * (√(y ^ 2))⁻¹
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp
  try ring

/-- `rule34` over ℝ, for a differentiable `u`: neither root of the printed result is ever real, and with the opposite signs under both
roots their product changes its sign. -/
def rule34_real_form : CRule := {rule34 with
  id := rule34.id ++ "_real_form"
  conditions := rule34.conditions ++ diffConds (inverseU .arcsinh)
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int 2))) (.int (-1)))))]}

/-- The heads `rule34_real_form` uses. -/
noncomputable def rule34_real_form.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.differentiable]

theorem rule34_real_form_v2fractional_real : CRule.HoldsFX rule34_real_form.heads rule34_real_form .real := by
  refine ⟨by simp [Supported, rule34_real_form.heads, Heads.derivative, Heads.differentiable], fun E hE => ?_⟩
  have rd := readsDerivative_real (by simp [rule34_real_form.heads]) hE
  have dd := readsDifferentiable_real (by simp [rule34_real_form.heads]) hE
  have L := Laws.realWith E
  have R := ReciprocalRoots.real E
  refine L.rec_one fun env hc t hF => ?_
  replace hc := L.of_conds hc
  replace hF := hF.mono fun v hv => (L.read _ _).2.2 hv
  have hu := hF.mono fun v hv => inverseHU_defined (f := .arcsinh) L (by decide) ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hF.self_of_nhds
  have D := diffConds_facts dd (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => inverseHU_read L (by decide) (by decide) env v hv)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  have k0 : RootOK (Interp.real.withExt E) ((Interp.real.withExt E).ext.fn "u" [t] ^ 2) := rootOK_real.2 (by positivity)
  have k1 : RootOK (Interp.real.withExt E) (1 + (Interp.real.withExt E).ext.fn "u" [t] ^ 2) := rootOK_real.2 (by positivity)
  have hφ := L.ratio_root_sq m2 k0
  have hW : HasDerivAt (fun v => (Interp.real.withExt E).fn .arcsinh ((Interp.real.withExt E).ext.fn "u" [v])⁻¹) _ t := ((InvCalc.realWith E).arcsinh _ hf).comp t (m2.fun_inv u0)
  rw [arccsch_root_real E _ u0] at hW
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬(Interp.real.withExt E).ext.fn "u" [t] * (Interp.real.withExt E).root (1 + (Interp.real.withExt E).ext.fn "u" [t] ^ 2) 2 = 0 := mul_ne_zero u0 w1
  have w4 := k0.1
  have w6 := k1.1
  simp only [rule34_real_form, rule34] at ht ⊢
  read_rule at ht ⊢
  have hA := (hasDerivAt_id' t).fun_mul hW
  have hψ := hφ
  refine ⟨fun v => v * (Interp.real.withExt E).fn .arcsinh ((Interp.real.withExt E).ext.fn "u" [v])⁻¹, fun v => ((Interp.real.withExt E).ext.fn "u" [v] * ((Interp.real.withExt E).root ((Interp.real.withExt E).ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hψ, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    beta_reduce
    generalize (Interp.real.withExt E).root (1 + (Interp.real.withExt E).ext.fn "u" [t] ^ 2) 2 = s at *
    generalize (Interp.real.withExt E).root ((Interp.real.withExt E).ext.fn "u" [t] ^ 2) 2 = q at *
    generalize (Interp.real.withExt E).fn .arcsinh ((Interp.real.withExt E).ext.fn "u" [t])⁻¹ = Y
    generalize (Interp.real.withExt E).ext.bind _ _ _ = W
    have w5 : (Interp.real.withExt E).ext.fn "u" [t] ^ 2 = q ^ 2 := w2.symm
    generalize (Interp.real.withExt E).ext.fn "u" [t] = u at *
    field_simp
    try simp only [w5]
    try ring
  all_goals
    repeat' first | assumption | apply And.intro
    all_goals first | assumption | tauto | ring1

/-- `rule36` over ℝ, for a differentiable `u`: neither root of the printed result is ever real, and with the opposite signs under both
roots their product changes its sign. -/
def rule36_real_form : CRule := {rule36 with
  id := rule36.id ++ "_real_form"
  conditions := rule36.conditions ++ diffConds (inverseU .arcsinh)
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int 2))) (.int (-1)))))]}

/-- The heads `rule36_real_form` uses. -/
noncomputable def rule36_real_form.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.differentiable]

theorem rule36_real_form_v2fractional_real : CRule.HoldsFX rule36_real_form.heads rule36_real_form .real := by
  refine ⟨by simp [Supported, rule36_real_form.heads, Heads.derivative, Heads.differentiable], fun E hE => ?_⟩
  have rd := readsDerivative_real (by simp [rule36_real_form.heads]) hE
  have dd := readsDifferentiable_real (by simp [rule36_real_form.heads]) hE
  have L := Laws.realWith E
  have R := ReciprocalRoots.real E
  refine L.rec_one fun env hc t hF => ?_
  replace hc := L.of_conds hc
  replace hF := hF.mono fun v hv => (L.read _ _).2.2 hv
  have hu := hF.mono fun v hv => inverseHU_defined (f := .arcsinh) L (by decide) ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hF.self_of_nhds
  have D := diffConds_facts dd (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => inverseHU_read L (by decide) (by decide) env v hv)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  have k0 : RootOK (Interp.real.withExt E) ((Interp.real.withExt E).ext.fn "u" [t] ^ 2) := rootOK_real.2 (by positivity)
  have k1 : RootOK (Interp.real.withExt E) (1 + (Interp.real.withExt E).ext.fn "u" [t] ^ 2) := rootOK_real.2 (by positivity)
  have hφ := L.ratio_root_sq m2 k0
  have hW : HasDerivAt (fun v => (Interp.real.withExt E).fn .arcsinh ((Interp.real.withExt E).ext.fn "u" [v])⁻¹) _ t := ((InvCalc.realWith E).arcsinh _ hf).comp t (m2.fun_inv u0)
  rw [arccsch_root_real E _ u0] at hW
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬(Interp.real.withExt E).ext.fn "u" [t] * (Interp.real.withExt E).root (1 + (Interp.real.withExt E).ext.fn "u" [t] ^ 2) 2 = 0 := mul_ne_zero u0 w1
  have w4 := k0.1
  have w6 := k1.1
  simp only [rule36_real_form, rule36] at ht ⊢
  read_rule at ht ⊢
  have hU : (PowerExt.realWith E).powDefined (env "c" + env "d" * t) (env "m") := by first | exact ht.1 | tauto
  obtain ⟨p1, d0⟩ : env "m" + 1 ≠ 0 ∧ env "d" ≠ 0 := by
    have h1 := hc _ List.mem_cons_self
    have h2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [CondF, evalF, Int.cast_neg, Int.cast_one, Int.cast_zero, ne_eq] at h1 h2
    exact ⟨fun h => h1.2.2 (by linear_combination h), h2.2.2⟩
  obtain ⟨d1, e1⟩ := L.pow_succ_exponent hU
  have dU : HasDerivAt (fun v => env "c" + env "d" * v) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have q6 : ¬env "d" * (env "m" + 1) = 0 := mul_ne_zero d0 p1
  have q7 : ¬env "d" * (env "m" + 1) * (Interp.real.withExt E).root ((Interp.real.withExt E).ext.fn "u" [t] ^ 2) 2 = 0 := mul_ne_zero q6 w0
  have hA := ((L.deriv_pow dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (env "d" * (env "m" + 1))⁻¹
  have hψ := (hφ.const_mul (env "b" * (env "d" * (env "m" + 1))⁻¹)).congr_deriv (mul_zero _)
  refine ⟨fun v => (PowerExt.realWith E).pow (env "c" + env "d" * v) (env "m" + 1) * (env "a" + env "b" * (Interp.real.withExt E).fn .arcsinh ((Interp.real.withExt E).ext.fn "u" [v])⁻¹) * (env "d" * (env "m" + 1))⁻¹, fun v => env "b" * (env "d" * (env "m" + 1))⁻¹ * ((Interp.real.withExt E).ext.fn "u" [v] * ((Interp.real.withExt E).root ((Interp.real.withExt E).ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hψ, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    beta_reduce
    rw [show env "m" + 1 + -1 = env "m" by ring, e1]
    generalize (PowerExt.realWith E).pow (env "c" + env "d" * t) (env "m") = X
    generalize env "c" + env "d" * t = Z
    generalize env "m" + 1 = p at *
    generalize (Interp.real.withExt E).root (1 + (Interp.real.withExt E).ext.fn "u" [t] ^ 2) 2 = s at *
    generalize (Interp.real.withExt E).root ((Interp.real.withExt E).ext.fn "u" [t] ^ 2) 2 = q at *
    generalize (Interp.real.withExt E).fn .arcsinh ((Interp.real.withExt E).ext.fn "u" [t])⁻¹ = Y
    generalize (Interp.real.withExt E).ext.bind _ _ _ = W
    have w5 : (Interp.real.withExt E).ext.fn "u" [t] ^ 2 = q ^ 2 := w2.symm
    generalize (Interp.real.withExt E).ext.fn "u" [t] = u at *
    field_simp
    try simp only [w5]
    try ring
  all_goals
    repeat' first | assumption | apply And.intro
    all_goals first | assumption | tauto | ring1

/-- `rule38` over ℝ, for a differentiable `u`: neither root of the printed result is ever real, and with the opposite signs under both
roots their product changes its sign. -/
def rule38_real_form : CRule := {rule38 with
  id := rule38.id ++ "_real_form"
  conditions := rule38.conditions ++ diffConds (inverseUV .arcsinh)
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int 2))) (.int (-1)))))]}

/-- The heads `rule38_real_form` uses. -/
noncomputable def rule38_real_form.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.differentiable]

theorem rule38_real_form_v2fractional_real : CRule.HoldsFX rule38_real_form.heads rule38_real_form .real := by
  refine ⟨by simp [Supported, rule38_real_form.heads, Heads.derivative, Heads.differentiable], fun E hE => ?_⟩
  have rd := readsDerivative_real (by simp [rule38_real_form.heads]) hE
  have dd := readsDifferentiable_real (by simp [rule38_real_form.heads]) hE
  have L := Laws.realWith E
  have R := ReciprocalRoots.real E
  refine L.shared_two fun env hc t hF => ?_
  replace hc := L.of_conds hc
  replace hF := hF.mono fun v hv => (L.read _ _).2.2 hv
  have hu := hF.mono fun v hv => inverseHU_defined (f := .arcsinh) L (by decide) ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hF.self_of_nhds
  have D := diffConds_facts dd (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => inverseHUV_read L (by decide) (by decide) (by decide) env v hv)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  have k0 : RootOK (Interp.real.withExt E) ((Interp.real.withExt E).ext.fn "u" [t] ^ 2) := rootOK_real.2 (by positivity)
  have k1 : RootOK (Interp.real.withExt E) (1 + (Interp.real.withExt E).ext.fn "u" [t] ^ 2) := rootOK_real.2 (by positivity)
  have hφ := L.ratio_root_sq m2 k0
  have hW : HasDerivAt (fun v => (Interp.real.withExt E).fn .arcsinh ((Interp.real.withExt E).ext.fn "u" [v])⁻¹) _ t := ((InvCalc.realWith E).arcsinh _ hf).comp t (m2.fun_inv u0)
  rw [arccsch_root_real E _ u0] at hW
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬(Interp.real.withExt E).ext.fn "u" [t] * (Interp.real.withExt E).root (1 + (Interp.real.withExt E).ext.fn "u" [t] ^ 2) 2 = 0 := mul_ne_zero u0 w1
  have w4 := k0.1
  have w6 := k1.1
  simp only [rule38_real_form, rule38] at ht ⊢
  read_rule at ht ⊢
  have hA := (hW.const_mul (env "b")).const_add (env "a")
  have hψ := (hφ.const_mul (env "b")).congr_deriv (mul_zero _)
  refine ⟨fun v => env "a" + env "b" * (Interp.real.withExt E).fn .arcsinh ((Interp.real.withExt E).ext.fn "u" [v])⁻¹, fun v => env "b" * ((Interp.real.withExt E).ext.fn "u" [v] * ((Interp.real.withExt E).root ((Interp.real.withExt E).ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v y z => ?_, hA, hψ, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    intros
    beta_reduce
    generalize (Interp.real.withExt E).root (1 + (Interp.real.withExt E).ext.fn "u" [t] ^ 2) 2 = s at *
    generalize (Interp.real.withExt E).root ((Interp.real.withExt E).ext.fn "u" [t] ^ 2) 2 = q at *
    generalize (Interp.real.withExt E).fn .arcsinh ((Interp.real.withExt E).ext.fn "u" [t])⁻¹ = Y
    generalize (Interp.real.withExt E).ext.bind _ _ _ = W
    have w5 : (Interp.real.withExt E).ext.fn "u" [t] ^ 2 = q ^ 2 := w2.symm
    generalize (Interp.real.withExt E).ext.fn "u" [t] = u at *
    field_simp
    try simp only [w5]
    try ring
  all_goals
    intros
    repeat' first | assumption | apply And.intro
    all_goals first | assumption | tauto | ring1

/-- `listRule36` over ℝ, for a differentiable `u`: neither root of the printed result is ever real, and with the opposite signs under both
roots their product changes its sign. -/
def listRule36_real_form : CRule := {listRule36 with
  id := listRule36.id ++ "_real_form"
  conditions := listRule36.conditions ++ diffConds (inverseUV .arcsinh)
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int 2))) (.int (-1)))))]}

/-- The heads `listRule36_real_form` uses. -/
noncomputable def listRule36_real_form.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.differentiable]

theorem listRule36_real_form_v2fractional_real : CRule.HoldsFX listRule36_real_form.heads listRule36_real_form .real := by
  refine ⟨by simp [Supported, listRule36_real_form.heads, Heads.derivative, Heads.differentiable], fun E hE => ?_⟩
  have rd := readsDerivative_real (by simp [listRule36_real_form.heads]) hE
  have dd := readsDifferentiable_real (by simp [listRule36_real_form.heads]) hE
  have L := Laws.realWith E
  have R := ReciprocalRoots.real E
  refine L.shared_two fun env hc t hF => ?_
  replace hc := L.of_conds hc
  replace hF := hF.mono fun v hv => (L.read _ _).2.2 hv
  have hu := hF.mono fun v hv => inverseHU_defined (f := .arcsinh) L (by decide) ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hF.self_of_nhds
  have D := diffConds_facts dd (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => inverseHUV_read L (by decide) (by decide) (by decide) env v hv)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, u0, hf⟩ := hu.self_of_nhds
  have k0 : RootOK (Interp.real.withExt E) ((Interp.real.withExt E).ext.fn "u" [t] ^ 2) := rootOK_real.2 (by positivity)
  have k1 : RootOK (Interp.real.withExt E) (1 + (Interp.real.withExt E).ext.fn "u" [t] ^ 2) := rootOK_real.2 (by positivity)
  have hφ := L.ratio_root_sq m2 k0
  have hW : HasDerivAt (fun v => (Interp.real.withExt E).fn .arcsinh ((Interp.real.withExt E).ext.fn "u" [v])⁻¹) _ t := ((InvCalc.realWith E).arcsinh _ hf).comp t (m2.fun_inv u0)
  rw [arccsch_root_real E _ u0] at hW
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬(Interp.real.withExt E).ext.fn "u" [t] * (Interp.real.withExt E).root (1 + (Interp.real.withExt E).ext.fn "u" [t] ^ 2) 2 = 0 := mul_ne_zero u0 w1
  have w4 := k0.1
  have w6 := k1.1
  simp only [listRule36_real_form, listRule36] at ht ⊢
  read_rule at ht ⊢
  have hA := (hW.const_mul (env "b")).const_add (env "a")
  have hψ := (hφ.const_mul (env "b")).congr_deriv (mul_zero _)
  refine ⟨fun v => env "a" + env "b" * (Interp.real.withExt E).fn .arcsinh ((Interp.real.withExt E).ext.fn "u" [v])⁻¹, fun v => env "b" * ((Interp.real.withExt E).ext.fn "u" [v] * ((Interp.real.withExt E).root ((Interp.real.withExt E).ext.fn "u" [v] ^ 2) 2)⁻¹), _, fun v y z => ?_, hA, hψ, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    try simp only [mul_inv]
    try ring
  rotate_right
  · clear hA hψ hφ hW
    intros
    beta_reduce
    generalize (Interp.real.withExt E).root (1 + (Interp.real.withExt E).ext.fn "u" [t] ^ 2) 2 = s at *
    generalize (Interp.real.withExt E).root ((Interp.real.withExt E).ext.fn "u" [t] ^ 2) 2 = q at *
    generalize (Interp.real.withExt E).fn .arcsinh ((Interp.real.withExt E).ext.fn "u" [t])⁻¹ = Y
    generalize (Interp.real.withExt E).ext.bind _ _ _ = W
    have w5 : (Interp.real.withExt E).ext.fn "u" [t] ^ 2 = q ^ 2 := w2.symm
    generalize (Interp.real.withExt E).ext.fn "u" [t] = u at *
    field_simp
    try simp only [w5]
    try ring
  all_goals
    intros
    repeat' first | assumption | apply And.intro
    all_goals first | assumption | tauto | ring1

end OSR.Rubi.S7_5_2
