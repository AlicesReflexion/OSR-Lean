module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_5_2.Stated2
public import OSR.Toolkit.InverseSecantFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionTwoIntegrals
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.2: integration by parts of a product with the inverse secant of a function

`u` is differentiable and constant on no interval, `Toolkit/InverseSecantFunctions.lean`. -/

namespace OSR.Rubi.S5_5_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule23` for a differentiable `u` that is constant on no interval, off the points with `u² = 1` over ℝ
and off the branch cut of `√(u²)` over ℂ. -/
def rule23_nonconstant : CRule := {rule23 with
  id := rule23.id ++ "_nonconstant"
  conditions := rule23.conditions ++ innerConds (inverseUV .arccos)
  offCutReal := [squareSubOne]
  offCutComplex := [squareU]}

noncomputable def rule23_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule23_nonconstant_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) (dn : ReadsNonconstant I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule23_nonconstant.body ∧
      (I.ext.fn "u" [env "x"] ≠ 0 → RootOK I (I.ext.fn "u" [env "x"] ^ 2) ∧ 1 - (I.ext.fn "u" [env "x"])⁻¹ ^ 2 ≠ 0))
    (hV : ∀ env, evalF I P env F = evalF I P env rule23_nonconstant.body) :
    AntiderivSharedHoldsF I P "x" rule23_nonconstant.conditions F rule23_nonconstant.result rule23_nonconstant.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
    (V' := derivative% {rule23 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))))
    (C' := derivative% {rule23 with
      result := (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩) fun env hc t hF hN y z hz => ?_
  replace hc := L.of_conds hc
  have hS := (hD _ ((L.read _ _).2.2 hF)).2
  replace hN := hN.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).1
  have hu := hN.mono fun v hv => inverseU_defined (f := .arccos) L (by decide) ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hN.self_of_nhds
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := innerConds_facts dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hN.mono fun v hv => inverseUV_read L (by decide) (by decide) (by decide) env v hv)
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
  simp only [rule23_nonconstant, rule23, Dom, val, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, evalF, evalArgsF, DefinedF,
    DefinedArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht hz ⊢
  have o0 := FnDeriv.arccos ic hf z0 rfl
  obtain ⟨o1, o2⟩ := o0
  have v1 : 1 + -(I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(I.ext.fn "u" [t] ^ 2)⁻¹ := by rw [inv_pow]
  have m5 : ∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] := hu.mono fun _ h => h.1
  have w5 := k0.2
  subst hz
  simp only [Int.cast_ofNat, v0, v1, k3]
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (generalize I.root (I.ext.fn "u" [t] ^ 2) 2 = r at *
       generalize I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2 = q at *
       try simp only [← w2]
       field_simp
       try simp only [← w2]
       try ring1)

theorem rule23_nonconstant_thin_real {E : Ext ℝ} (hE : E.Admits HeadSem.real rule23_nonconstant.heads) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" rule23_nonconstant.conditions rule23_nonconstant.body [squareSubOne] :=
  cutThin_inverseU_real (f := .arccos) (by decide) (by decide) (readsDifferentiable_real (by simp [rule23_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule23_nonconstant.heads]) hE)
    (fun _ h => h) (inverseUV_read (.realWith E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rule23_nonconstant_v2fractional_real : CRule.HoldsFX rule23_nonconstant.heads rule23_nonconstant .real :=
  ⟨by simp [Supported, rule23_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rule23_nonconstant_thin_real hE).covers,
    rule23_nonconstant_by_parts (.realWith E) (InvCalc.realWith E) (.real E)
      (readsDerivative_real (by simp [rule23_nonconstant.heads]) hE) (readsDifferentiable_real (by simp [rule23_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule23_nonconstant.heads]) hE)
      (fun _ h => inverseU_offCut_real h) fun _ => evalF_cutAway _ _⟩⟩

/-- No interval is left out. -/
theorem rule23_nonconstant_offCutThin_real : rule23_nonconstant.OffCutThinReal rule23_nonconstant.heads := fun _ hE => rule23_nonconstant_thin_real hE

/-- Off the branch cut of `√(u²)`. -/
theorem rule23_nonconstant_v2fractional_complex : CRule.HoldsFX rule23_nonconstant.heads rule23_nonconstant .complex :=
  ⟨by simp [Supported, rule23_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨cutThin_inverseU_complex (f := .arccos) (by decide) (by decide)
        (readsDifferentiable_complex (by simp [rule23_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [rule23_nonconstant.heads]) hE) (inverseUV_read (.complexWith E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    rule23_nonconstant_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (readsDerivative_complex (by simp [rule23_nonconstant.heads]) hE) (readsDifferentiable_complex (by simp [rule23_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [rule23_nonconstant.heads]) hE)
      (fun _ h => inverseU_offCut_complex (f := .arccos) (by decide) (by decide) (fun _ h => h) h) fun _ => evalF_cutAway _ _⟩⟩

/-- `rule24` for a differentiable `u` that is constant on no interval, off the points with `u² = 1` over ℝ
and off the branch cut of `√(u²)` over ℂ. -/
def rule24_nonconstant : CRule := {rule24 with
  id := rule24.id ++ "_nonconstant"
  conditions := rule24.conditions ++ innerConds (inverseUV .arcsin)
  offCutReal := [squareSubOne]
  offCutComplex := [squareU]}

noncomputable def rule24_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule24_nonconstant_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) (dn : ReadsNonconstant I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule24_nonconstant.body ∧
      (I.ext.fn "u" [env "x"] ≠ 0 → RootOK I (I.ext.fn "u" [env "x"] ^ 2) ∧ 1 - (I.ext.fn "u" [env "x"])⁻¹ ^ 2 ≠ 0))
    (hV : ∀ env, evalF I P env F = evalF I P env rule24_nonconstant.body) :
    AntiderivSharedHoldsF I P "x" rule24_nonconstant.conditions F rule24_nonconstant.result rule24_nonconstant.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
    (V' := derivative% {rule24 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))))
    (C' := derivative% {rule24 with
      result := (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hc t hF hN y z hz => ?_
  replace hc := L.of_conds hc
  have hS := (hD _ ((L.read _ _).2.2 hF)).2
  replace hN := hN.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).1
  have hu := hN.mono fun v hv => inverseU_defined (f := .arcsin) L (by decide) ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hN.self_of_nhds
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := innerConds_facts dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hN.mono fun v hv => inverseUV_read L (by decide) (by decide) (by decide) env v hv)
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
  simp only [rule24_nonconstant, rule24, Dom, val, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, evalF, evalArgsF, DefinedF,
    DefinedArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht hz ⊢
  have o0 := FnDeriv.arcsin ic hf z0 rfl
  obtain ⟨o1, o2⟩ := o0
  have v1 : 1 + -(I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(I.ext.fn "u" [t] ^ 2)⁻¹ := by rw [inv_pow]
  have m5 : ∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] := hu.mono fun _ h => h.1
  have w5 := k0.2
  subst hz
  simp only [Int.cast_ofNat, v0, v1, k3]
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (generalize I.root (I.ext.fn "u" [t] ^ 2) 2 = r at *
       generalize I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2 = q at *
       try simp only [← w2]
       field_simp
       try simp only [← w2]
       try ring1)

theorem rule24_nonconstant_thin_real {E : Ext ℝ} (hE : E.Admits HeadSem.real rule24_nonconstant.heads) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" rule24_nonconstant.conditions rule24_nonconstant.body [squareSubOne] :=
  cutThin_inverseU_real (f := .arcsin) (by decide) (by decide) (readsDifferentiable_real (by simp [rule24_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule24_nonconstant.heads]) hE)
    (fun _ h => h) (inverseUV_read (.realWith E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rule24_nonconstant_v2fractional_real : CRule.HoldsFX rule24_nonconstant.heads rule24_nonconstant .real :=
  ⟨by simp [Supported, rule24_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rule24_nonconstant_thin_real hE).covers,
    rule24_nonconstant_by_parts (.realWith E) (InvCalc.realWith E) (.real E)
      (readsDerivative_real (by simp [rule24_nonconstant.heads]) hE) (readsDifferentiable_real (by simp [rule24_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule24_nonconstant.heads]) hE)
      (fun _ h => inverseU_offCut_real h) fun _ => evalF_cutAway _ _⟩⟩

/-- No interval is left out. -/
theorem rule24_nonconstant_offCutThin_real : rule24_nonconstant.OffCutThinReal rule24_nonconstant.heads := fun _ hE => rule24_nonconstant_thin_real hE

/-- Off the branch cut of `√(u²)`. -/
theorem rule24_nonconstant_v2fractional_complex : CRule.HoldsFX rule24_nonconstant.heads rule24_nonconstant .complex :=
  ⟨by simp [Supported, rule24_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨cutThin_inverseU_complex (f := .arcsin) (by decide) (by decide)
        (readsDifferentiable_complex (by simp [rule24_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [rule24_nonconstant.heads]) hE) (inverseUV_read (.complexWith E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    rule24_nonconstant_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (readsDerivative_complex (by simp [rule24_nonconstant.heads]) hE) (readsDifferentiable_complex (by simp [rule24_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [rule24_nonconstant.heads]) hE)
      (fun _ h => inverseU_offCut_complex (f := .arcsin) (by decide) (by decide) (fun _ h => h) h) fun _ => evalF_cutAway _ _⟩⟩

/-- `listRule23` for a differentiable `u` that is constant on no interval, off the points with `u² = 1` over ℝ
and off the branch cut of `√(u²)` over ℂ. -/
def listRule23_nonconstant : CRule := {listRule23 with
  id := listRule23.id ++ "_nonconstant"
  conditions := listRule23.conditions ++ innerConds (inverseUV .arccos)
  offCutReal := [squareSubOne]
  offCutComplex := [squareU]}

noncomputable def listRule23_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem listRule23_nonconstant_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) (dn : ReadsNonconstant I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env listRule23_nonconstant.body ∧
      (I.ext.fn "u" [env "x"] ≠ 0 → RootOK I (I.ext.fn "u" [env "x"] ^ 2) ∧ 1 - (I.ext.fn "u" [env "x"])⁻¹ ^ 2 ≠ 0))
    (hV : ∀ env, evalF I P env F = evalF I P env listRule23_nonconstant.body) :
    AntiderivSharedHoldsF I P "x" listRule23_nonconstant.conditions F listRule23_nonconstant.result listRule23_nonconstant.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
    (V' := derivative% {listRule23 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))))
    (C' := derivative% {listRule23 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hc t hF hN y z hz => ?_
  replace hc := L.of_conds hc
  have hS := (hD _ ((L.read _ _).2.2 hF)).2
  replace hN := hN.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).1
  have hu := hN.mono fun v hv => inverseU_defined (f := .arccos) L (by decide) ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hN.self_of_nhds
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := innerConds_facts dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hN.mono fun v hv => inverseUV_read L (by decide) (by decide) (by decide) env v hv)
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
  simp only [listRule23_nonconstant, listRule23, Dom, val, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, evalF, evalArgsF, DefinedF,
    DefinedArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht hz ⊢
  have o0 := FnDeriv.arccos ic hf z0 rfl
  obtain ⟨o1, o2⟩ := o0
  have v1 : 1 + -(I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(I.ext.fn "u" [t] ^ 2)⁻¹ := by rw [inv_pow]
  have m5 : ∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] := hu.mono fun _ h => h.1
  have w5 := k0.2
  subst hz
  simp only [Int.cast_ofNat, v0, v1, k3]
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (generalize I.root (I.ext.fn "u" [t] ^ 2) 2 = r at *
       generalize I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2 = q at *
       try simp only [← w2]
       field_simp
       try simp only [← w2]
       try ring1)

theorem listRule23_nonconstant_thin_real {E : Ext ℝ} (hE : E.Admits HeadSem.real listRule23_nonconstant.heads) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" listRule23_nonconstant.conditions listRule23_nonconstant.body [squareSubOne] :=
  cutThin_inverseU_real (f := .arccos) (by decide) (by decide) (readsDifferentiable_real (by simp [listRule23_nonconstant.heads]) hE) (readsNonconstant_real (by simp [listRule23_nonconstant.heads]) hE)
    (fun _ h => h) (inverseUV_read (.realWith E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem listRule23_nonconstant_v2fractional_real : CRule.HoldsFX listRule23_nonconstant.heads listRule23_nonconstant .real :=
  ⟨by simp [Supported, listRule23_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(listRule23_nonconstant_thin_real hE).covers,
    listRule23_nonconstant_by_parts (.realWith E) (InvCalc.realWith E) (.real E)
      (readsDerivative_real (by simp [listRule23_nonconstant.heads]) hE) (readsDifferentiable_real (by simp [listRule23_nonconstant.heads]) hE) (readsNonconstant_real (by simp [listRule23_nonconstant.heads]) hE)
      (fun _ h => inverseU_offCut_real h) fun _ => evalF_cutAway _ _⟩⟩

/-- No interval is left out. -/
theorem listRule23_nonconstant_offCutThin_real : listRule23_nonconstant.OffCutThinReal listRule23_nonconstant.heads := fun _ hE => listRule23_nonconstant_thin_real hE

/-- Off the branch cut of `√(u²)`. -/
theorem listRule23_nonconstant_v2fractional_complex : CRule.HoldsFX listRule23_nonconstant.heads listRule23_nonconstant .complex :=
  ⟨by simp [Supported, listRule23_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨cutThin_inverseU_complex (f := .arccos) (by decide) (by decide)
        (readsDifferentiable_complex (by simp [listRule23_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [listRule23_nonconstant.heads]) hE) (inverseUV_read (.complexWith E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    listRule23_nonconstant_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (readsDerivative_complex (by simp [listRule23_nonconstant.heads]) hE) (readsDifferentiable_complex (by simp [listRule23_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [listRule23_nonconstant.heads]) hE)
      (fun _ h => inverseU_offCut_complex (f := .arccos) (by decide) (by decide) (fun _ h => h) h) fun _ => evalF_cutAway _ _⟩⟩

/-- `listRule24` for a differentiable `u` that is constant on no interval, off the points with `u² = 1` over ℝ
and off the branch cut of `√(u²)` over ℂ. -/
def listRule24_nonconstant : CRule := {listRule24 with
  id := listRule24.id ++ "_nonconstant"
  conditions := listRule24.conditions ++ innerConds (inverseUV .arcsin)
  offCutReal := [squareSubOne]
  offCutComplex := [squareU]}

noncomputable def listRule24_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem listRule24_nonconstant_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) (dn : ReadsNonconstant I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env listRule24_nonconstant.body ∧
      (I.ext.fn "u" [env "x"] ≠ 0 → RootOK I (I.ext.fn "u" [env "x"] ^ 2) ∧ 1 - (I.ext.fn "u" [env "x"])⁻¹ ^ 2 ≠ 0))
    (hV : ∀ env, evalF I P env F = evalF I P env listRule24_nonconstant.body) :
    AntiderivSharedHoldsF I P "x" listRule24_nonconstant.conditions F listRule24_nonconstant.result listRule24_nonconstant.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
    (V' := derivative% {listRule24 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))))
    (C' := derivative% {listRule24 with
      result := (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hc t hF hN y z hz => ?_
  replace hc := L.of_conds hc
  have hS := (hD _ ((L.read _ _).2.2 hF)).2
  replace hN := hN.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).1
  have hu := hN.mono fun v hv => inverseU_defined (f := .arcsin) L (by decide) ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hN.self_of_nhds
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := innerConds_facts dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hN.mono fun v hv => inverseUV_read L (by decide) (by decide) (by decide) env v hv)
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
  simp only [listRule24_nonconstant, listRule24, Dom, val, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, evalF, evalArgsF, DefinedF,
    DefinedArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht hz ⊢
  have o0 := FnDeriv.arcsin ic hf z0 rfl
  obtain ⟨o1, o2⟩ := o0
  have v1 : 1 + -(I.ext.fn "u" [t])⁻¹ ^ 2 = 1 + -(I.ext.fn "u" [t] ^ 2)⁻¹ := by rw [inv_pow]
  have m5 : ∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] := hu.mono fun _ h => h.1
  have w5 := k0.2
  subst hz
  simp only [Int.cast_ofNat, v0, v1, k3]
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (generalize I.root (I.ext.fn "u" [t] ^ 2) 2 = r at *
       generalize I.root (1 + -(I.ext.fn "u" [t] ^ 2)⁻¹) 2 = q at *
       try simp only [← w2]
       field_simp
       try simp only [← w2]
       try ring1)

theorem listRule24_nonconstant_thin_real {E : Ext ℝ} (hE : E.Admits HeadSem.real listRule24_nonconstant.heads) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" listRule24_nonconstant.conditions listRule24_nonconstant.body [squareSubOne] :=
  cutThin_inverseU_real (f := .arcsin) (by decide) (by decide) (readsDifferentiable_real (by simp [listRule24_nonconstant.heads]) hE) (readsNonconstant_real (by simp [listRule24_nonconstant.heads]) hE)
    (fun _ h => h) (inverseUV_read (.realWith E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem listRule24_nonconstant_v2fractional_real : CRule.HoldsFX listRule24_nonconstant.heads listRule24_nonconstant .real :=
  ⟨by simp [Supported, listRule24_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(listRule24_nonconstant_thin_real hE).covers,
    listRule24_nonconstant_by_parts (.realWith E) (InvCalc.realWith E) (.real E)
      (readsDerivative_real (by simp [listRule24_nonconstant.heads]) hE) (readsDifferentiable_real (by simp [listRule24_nonconstant.heads]) hE) (readsNonconstant_real (by simp [listRule24_nonconstant.heads]) hE)
      (fun _ h => inverseU_offCut_real h) fun _ => evalF_cutAway _ _⟩⟩

/-- No interval is left out. -/
theorem listRule24_nonconstant_offCutThin_real : listRule24_nonconstant.OffCutThinReal listRule24_nonconstant.heads := fun _ hE => listRule24_nonconstant_thin_real hE

/-- Off the branch cut of `√(u²)`. -/
theorem listRule24_nonconstant_v2fractional_complex : CRule.HoldsFX listRule24_nonconstant.heads listRule24_nonconstant .complex :=
  ⟨by simp [Supported, listRule24_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨cutThin_inverseU_complex (f := .arcsin) (by decide) (by decide)
        (readsDifferentiable_complex (by simp [listRule24_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [listRule24_nonconstant.heads]) hE) (inverseUV_read (.complexWith E) (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h,
    listRule24_nonconstant_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (readsDerivative_complex (by simp [listRule24_nonconstant.heads]) hE) (readsDifferentiable_complex (by simp [listRule24_nonconstant.heads]) hE) (readsNonconstant_complex (by simp [listRule24_nonconstant.heads]) hE)
      (fun _ h => inverseU_offCut_complex (f := .arcsin) (by decide) (by decide) (fun _ h => h) h) fun _ => evalF_cutAway _ _⟩⟩


end

end OSR.Rubi.S5_5_2
