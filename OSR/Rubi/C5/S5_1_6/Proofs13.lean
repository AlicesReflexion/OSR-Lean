module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_1_6.Stated2
public import OSR.Toolkit.InverseSineFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionTwoIntegrals
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: integration by parts of a product with the inverse sine of a function over ℝ

`u` is differentiable and constant on no interval, `Toolkit/InverseSineFunctions.lean`. -/

namespace OSR.Rubi.S5_1_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule42` over ℝ for a differentiable `u` that is constant on no interval, off the points with `u² = 1`. -/
def rule42_nonconstant : CRule := {rule42 with
  id := rule42.id ++ "_nonconstant"
  conditions := rule42.conditions ++ innerConds (productUV .arcsin)
  offCutReal := [oneSubSquare]}

noncomputable def rule42_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule42_nonconstant_by_parts {E : Ext ℝ} (rd : ReadsDerivative (Interp.real.withExt E))
    (dd : ReadsDifferentiable (Interp.real.withExt E)) (dn : ReadsNonconstant (Interp.real.withExt E)) :
    AntiderivSharedHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule42_nonconstant.conditions
      (cutAway rule42_nonconstant.body [oneSubSquare]) rule42_nonconstant.result rule42_nonconstant.integrals := by
  have L := Laws.realWith E
  have ic := InvCalc.realWith E
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin innerU))))
    (V' := derivative% {rule42 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin innerU)))
      integrals := []})
    (C := .var "b")
    (C' := derivative% {rule42 with
      result := .var "b"
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩) fun env hc t hF hN y z hz => ?_
  replace hc := L.of_conds hc
  replace hN := hN.mono fun v hv => arcsinU_offCut_real ((L.read _ _).2.2 hv)
  have hu := hN.mono fun v hv => innerU_defined (f := .arcsin) (by decide) ((definedF_within _ (by decide)).1 hv.1)
  have hS := hN.self_of_nhds.2
  have ht := (L.read _ _).2.1 hN.self_of_nhds.1
  rw [← (L.read _ (cutAway _ _)).1, evalF_cutAway, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := innerConds_facts dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1)
    (hN.mono fun v hv => productUV_read (by decide) (by decide) (by decide) env v hv.1)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, hf⟩ := hu.self_of_nhds
  have hr := ic.arcsin_root _ hf
  have h0 := ic.root_ne hr hS
  obtain ⟨o1, o2⟩ := FnDeriv.arcsin ic hf hS rfl
  have e1 : 1 - (Interp.real.withExt E).ext.fn "u" [t] ^ 2 = 1 + -1 * (Interp.real.withExt E).ext.fn "u" [t] ^ 2 := by ring
  have e2 : 1 + -(Interp.real.withExt E).ext.fn "u" [t] ^ 2 = 1 + -1 * (Interp.real.withExt E).ext.fn "u" [t] ^ 2 := by ring
  rw [e1] at hr h0
  have m5 : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).ext.fnDefined "u" [v] := hu.mono fun _ h => h.1
  simp only [rule42_nonconstant, rule42, Dom, val, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, evalF, evalArgsF, DefinedF,
    DefinedArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht hz ⊢
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (simp only [e2]; ring1)
    | (simp only [e2]; tauto)
    | (simp only [e2]; push_cast; ring1)
    | exact_mod_cast hr.1
    | exact hr.2
    | exact hf.1
    | exact hf.2

theorem rule42_nonconstant_thin_real {E : Ext ℝ} (hE : E.Admits HeadSem.real rule42_nonconstant.heads) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" rule42_nonconstant.conditions rule42_nonconstant.body [oneSubSquare] :=
  cutThin_innerU_real (f := .arcsin) (by decide) (by decide) (readsDifferentiable_real (by simp [rule42_nonconstant.heads]) hE)
    (readsNonconstant_real (by simp [rule42_nonconstant.heads]) hE) (fun _ h => h)
    (productUV_read (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rule42_nonconstant_v2fractional_real : CRule.HoldsFX rule42_nonconstant.heads rule42_nonconstant .real :=
  ⟨by simp [Supported, rule42_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rule42_nonconstant_thin_real hE).covers,
    rule42_nonconstant_by_parts (readsDerivative_real (by simp [rule42_nonconstant.heads]) hE)
      (readsDifferentiable_real (by simp [rule42_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule42_nonconstant.heads]) hE)⟩⟩

/-- No interval is left out. -/
theorem rule42_nonconstant_offCutThin_real : rule42_nonconstant.OffCutThinReal rule42_nonconstant.heads := fun _ hE => rule42_nonconstant_thin_real hE

/-- `rule43` over ℝ for a differentiable `u` that is constant on no interval, off the points with `u² = 1`. -/
def rule43_nonconstant : CRule := {rule43 with
  id := rule43.id ++ "_nonconstant"
  conditions := rule43.conditions ++ innerConds (productUV .arccos)
  offCutReal := [oneSubSquare]}

noncomputable def rule43_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule43_nonconstant_by_parts {E : Ext ℝ} (rd : ReadsDerivative (Interp.real.withExt E))
    (dd : ReadsDifferentiable (Interp.real.withExt E)) (dn : ReadsNonconstant (Interp.real.withExt E)) :
    AntiderivSharedHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule43_nonconstant.conditions
      (cutAway rule43_nonconstant.body [oneSubSquare]) rule43_nonconstant.result rule43_nonconstant.integrals := by
  have L := Laws.realWith E
  have ic := InvCalc.realWith E
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos innerU))))
    (V' := derivative% {rule43 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos innerU)))
      integrals := []})
    (C := .var "b")
    (C' := derivative% {rule43 with
      result := .var "b"
      integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hc t hF hN y z hz => ?_
  replace hc := L.of_conds hc
  replace hN := hN.mono fun v hv => arcsinU_offCut_real ((L.read _ _).2.2 hv)
  have hu := hN.mono fun v hv => innerU_defined (f := .arccos) (by decide) ((definedF_within _ (by decide)).1 hv.1)
  have hS := hN.self_of_nhds.2
  have ht := (L.read _ _).2.1 hN.self_of_nhds.1
  rw [← (L.read _ (cutAway _ _)).1, evalF_cutAway, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := innerConds_facts dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1)
    (hN.mono fun v hv => productUV_read (by decide) (by decide) (by decide) env v hv.1)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, hf⟩ := hu.self_of_nhds
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  have h0 := ic.root_ne hr hS
  obtain ⟨o1, o2⟩ := FnDeriv.arccos ic hf hS rfl
  have e1 : 1 - (Interp.real.withExt E).ext.fn "u" [t] ^ 2 = 1 + -1 * (Interp.real.withExt E).ext.fn "u" [t] ^ 2 := by ring
  have e2 : 1 + -(Interp.real.withExt E).ext.fn "u" [t] ^ 2 = 1 + -1 * (Interp.real.withExt E).ext.fn "u" [t] ^ 2 := by ring
  rw [e1] at hr h0
  have m5 : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).ext.fnDefined "u" [v] := hu.mono fun _ h => h.1
  simp only [rule43_nonconstant, rule43, Dom, val, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, evalF, evalArgsF, DefinedF,
    DefinedArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht hz ⊢
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (simp only [e2]; ring1)
    | (simp only [e2]; tauto)
    | (simp only [e2]; push_cast; ring1)
    | exact_mod_cast hr.1
    | exact hr.2
    | exact hf.1
    | exact hf.2

theorem rule43_nonconstant_thin_real {E : Ext ℝ} (hE : E.Admits HeadSem.real rule43_nonconstant.heads) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" rule43_nonconstant.conditions rule43_nonconstant.body [oneSubSquare] :=
  cutThin_innerU_real (f := .arccos) (by decide) (by decide) (readsDifferentiable_real (by simp [rule43_nonconstant.heads]) hE)
    (readsNonconstant_real (by simp [rule43_nonconstant.heads]) hE) (fun _ h => h)
    (productUV_read (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem rule43_nonconstant_v2fractional_real : CRule.HoldsFX rule43_nonconstant.heads rule43_nonconstant .real :=
  ⟨by simp [Supported, rule43_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(rule43_nonconstant_thin_real hE).covers,
    rule43_nonconstant_by_parts (readsDerivative_real (by simp [rule43_nonconstant.heads]) hE)
      (readsDifferentiable_real (by simp [rule43_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule43_nonconstant.heads]) hE)⟩⟩

/-- No interval is left out. -/
theorem rule43_nonconstant_offCutThin_real : rule43_nonconstant.OffCutThinReal rule43_nonconstant.heads := fun _ hE => rule43_nonconstant_thin_real hE

/-- `listRule42` over ℝ for a differentiable `u` that is constant on no interval, off the points with `u² = 1`. -/
def listRule42_nonconstant : CRule := {listRule42 with
  id := listRule42.id ++ "_nonconstant"
  conditions := listRule42.conditions ++ innerConds (productUV .arcsin)
  offCutReal := [oneSubSquare]}

noncomputable def listRule42_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem listRule42_nonconstant_by_parts {E : Ext ℝ} (rd : ReadsDerivative (Interp.real.withExt E))
    (dd : ReadsDifferentiable (Interp.real.withExt E)) (dn : ReadsNonconstant (Interp.real.withExt E)) :
    AntiderivSharedHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" listRule42_nonconstant.conditions
      (cutAway listRule42_nonconstant.body [oneSubSquare]) listRule42_nonconstant.result listRule42_nonconstant.integrals := by
  have L := Laws.realWith E
  have ic := InvCalc.realWith E
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin innerU))))
    (V' := derivative% {listRule42 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin innerU)))
      integrals := []})
    (C := .app2 .mul (.int (-1)) (.var "b"))
    (C' := derivative% {listRule42 with
      result := .app2 .mul (.int (-1)) (.var "b")
      integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hc t hF hN y z hz => ?_
  replace hc := L.of_conds hc
  replace hN := hN.mono fun v hv => arcsinU_offCut_real ((L.read _ _).2.2 hv)
  have hu := hN.mono fun v hv => innerU_defined (f := .arcsin) (by decide) ((definedF_within _ (by decide)).1 hv.1)
  have hS := hN.self_of_nhds.2
  have ht := (L.read _ _).2.1 hN.self_of_nhds.1
  rw [← (L.read _ (cutAway _ _)).1, evalF_cutAway, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := innerConds_facts dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1)
    (hN.mono fun v hv => productUV_read (by decide) (by decide) (by decide) env v hv.1)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, hf⟩ := hu.self_of_nhds
  have hr := ic.arcsin_root _ hf
  have h0 := ic.root_ne hr hS
  obtain ⟨o1, o2⟩ := FnDeriv.arcsin ic hf hS rfl
  have e1 : 1 - (Interp.real.withExt E).ext.fn "u" [t] ^ 2 = 1 + -1 * (Interp.real.withExt E).ext.fn "u" [t] ^ 2 := by ring
  have e2 : 1 + -(Interp.real.withExt E).ext.fn "u" [t] ^ 2 = 1 + -1 * (Interp.real.withExt E).ext.fn "u" [t] ^ 2 := by ring
  rw [e1] at hr h0
  have m5 : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).ext.fnDefined "u" [v] := hu.mono fun _ h => h.1
  simp only [listRule42_nonconstant, listRule42, Dom, val, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, evalF, evalArgsF, DefinedF,
    DefinedArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht hz ⊢
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (simp only [e2]; ring1)
    | (simp only [e2]; tauto)
    | (simp only [e2]; push_cast; ring1)
    | exact_mod_cast hr.1
    | exact hr.2
    | exact hf.1
    | exact hf.2

theorem listRule42_nonconstant_thin_real {E : Ext ℝ} (hE : E.Admits HeadSem.real listRule42_nonconstant.heads) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" listRule42_nonconstant.conditions listRule42_nonconstant.body [oneSubSquare] :=
  cutThin_innerU_real (f := .arcsin) (by decide) (by decide) (readsDifferentiable_real (by simp [listRule42_nonconstant.heads]) hE)
    (readsNonconstant_real (by simp [listRule42_nonconstant.heads]) hE) (fun _ h => h)
    (productUV_read (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem listRule42_nonconstant_v2fractional_real : CRule.HoldsFX listRule42_nonconstant.heads listRule42_nonconstant .real :=
  ⟨by simp [Supported, listRule42_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(listRule42_nonconstant_thin_real hE).covers,
    listRule42_nonconstant_by_parts (readsDerivative_real (by simp [listRule42_nonconstant.heads]) hE)
      (readsDifferentiable_real (by simp [listRule42_nonconstant.heads]) hE) (readsNonconstant_real (by simp [listRule42_nonconstant.heads]) hE)⟩⟩

/-- No interval is left out. -/
theorem listRule42_nonconstant_offCutThin_real : listRule42_nonconstant.OffCutThinReal listRule42_nonconstant.heads := fun _ hE => listRule42_nonconstant_thin_real hE

/-- `listRule43` over ℝ for a differentiable `u` that is constant on no interval, off the points with `u² = 1`. -/
def listRule43_nonconstant : CRule := {listRule43 with
  id := listRule43.id ++ "_nonconstant"
  conditions := listRule43.conditions ++ innerConds (productUV .arccos)
  offCutReal := [oneSubSquare]}

noncomputable def listRule43_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem listRule43_nonconstant_by_parts {E : Ext ℝ} (rd : ReadsDerivative (Interp.real.withExt E))
    (dd : ReadsDifferentiable (Interp.real.withExt E)) (dn : ReadsNonconstant (Interp.real.withExt E)) :
    AntiderivSharedHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" listRule43_nonconstant.conditions
      (cutAway listRule43_nonconstant.body [oneSubSquare]) listRule43_nonconstant.result listRule43_nonconstant.integrals := by
  have L := Laws.realWith E
  have ic := InvCalc.realWith E
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos innerU))))
    (V' := derivative% {listRule43 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos innerU)))
      integrals := []})
    (C := .var "b")
    (C' := derivative% {listRule43 with
      result := .var "b"
      integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hc t hF hN y z hz => ?_
  replace hc := L.of_conds hc
  replace hN := hN.mono fun v hv => arcsinU_offCut_real ((L.read _ _).2.2 hv)
  have hu := hN.mono fun v hv => innerU_defined (f := .arccos) (by decide) ((definedF_within _ (by decide)).1 hv.1)
  have hS := hN.self_of_nhds.2
  have ht := (L.read _ _).2.1 hN.self_of_nhds.1
  rw [← (L.read _ (cutAway _ _)).1, evalF_cutAway, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, N⟩ := innerConds_facts dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1)
    (hN.mono fun v hv => productUV_read (by decide) (by decide) (by decide) env v hv.1)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, hf⟩ := hu.self_of_nhds
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  have h0 := ic.root_ne hr hS
  obtain ⟨o1, o2⟩ := FnDeriv.arccos ic hf hS rfl
  have e1 : 1 - (Interp.real.withExt E).ext.fn "u" [t] ^ 2 = 1 + -1 * (Interp.real.withExt E).ext.fn "u" [t] ^ 2 := by ring
  have e2 : 1 + -(Interp.real.withExt E).ext.fn "u" [t] ^ 2 = 1 + -1 * (Interp.real.withExt E).ext.fn "u" [t] ^ 2 := by ring
  rw [e1] at hr h0
  have m5 : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).ext.fnDefined "u" [v] := hu.mono fun _ h => h.1
  simp only [listRule43_nonconstant, listRule43, Dom, val, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, evalF, evalArgsF, DefinedF,
    DefinedArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht hz ⊢
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (simp only [e2]; ring1)
    | (simp only [e2]; tauto)
    | (simp only [e2]; push_cast; ring1)
    | exact_mod_cast hr.1
    | exact hr.2
    | exact hf.1
    | exact hf.2

theorem listRule43_nonconstant_thin_real {E : Ext ℝ} (hE : E.Admits HeadSem.real listRule43_nonconstant.heads) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" listRule43_nonconstant.conditions listRule43_nonconstant.body [oneSubSquare] :=
  cutThin_innerU_real (f := .arccos) (by decide) (by decide) (readsDifferentiable_real (by simp [listRule43_nonconstant.heads]) hE)
    (readsNonconstant_real (by simp [listRule43_nonconstant.heads]) hE) (fun _ h => h)
    (productUV_read (by decide) (by decide) (by decide)) fun _ h => List.mem_append_right _ h

theorem listRule43_nonconstant_v2fractional_real : CRule.HoldsFX listRule43_nonconstant.heads listRule43_nonconstant .real :=
  ⟨by simp [Supported, listRule43_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant,
      Heads.nonconstantSymbol], fun E hE => ⟨(listRule43_nonconstant_thin_real hE).covers,
    listRule43_nonconstant_by_parts (readsDerivative_real (by simp [listRule43_nonconstant.heads]) hE)
      (readsDifferentiable_real (by simp [listRule43_nonconstant.heads]) hE) (readsNonconstant_real (by simp [listRule43_nonconstant.heads]) hE)⟩⟩

/-- No interval is left out. -/
theorem listRule43_nonconstant_offCutThin_real : listRule43_nonconstant.OffCutThinReal listRule43_nonconstant.heads := fun _ hE => listRule43_nonconstant_thin_real hE

end

end OSR.Rubi.S5_1_6
