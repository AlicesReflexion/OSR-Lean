module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_1_6.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: proofs by parts with an arbitrary inner function (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_1_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule42` where the inner function is differentiable. -/
def rule42_differentiable : CRule := {rule42 with
  id := rule42.id ++ "_differentiable"
  conditions := rule42.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arcsin (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def rule42_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule42_differentiable_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (he : ∀ u,
    I.fnDefined .arcsin u → 1 - u ^ 2 ≠ 0)
    (hi : Invertible (I.fn .arcsin) (I.fnDefined .arcsin))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" rule42_differentiable.conditions rule42_differentiable.body
        rule42_differentiable.result rule42_differentiable.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.fn "u" (.args [(.var "x")]))))))
    (V' := derivative% {rule42 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.fn "u" (.args
          [(.var "x")])))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2"))))
    (T' := derivative% {rule42 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rule42_differentiable, rule42, List.cons_append, List.nil_append, Conds, CondVal,
      CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ (I.fnDefined .arcsin) (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.inner hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arcsin) (I.ext.fn "u" [x]) := by tauto
  have hr := ic.arcsin_root _ hf
  obtain ⟨s, o⟩ := FnDeriv.arcsin ic hf (he _ hf) rfl
  have h0 := L.root_ne hr (he _ hf)
  have e1 : 1 - I.ext.fn "u" [x] ^ 2 = 1 + -1 * I.ext.fn "u" [x] ^ 2 := by ring
  have e2 : 1 + -I.ext.fn "u" [x] ^ 2 = 1 + -1 * I.ext.fn "u" [x] ^ 2 := by ring
  rw [e1] at hr h0
  have k3 := k1.1
  have k4 := k1.2
  try have k5 := k2.1
  try have k6 := k2.2
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (simp only [e2]; ring1)
    | (simp only [e2]; tauto)

/-- The condition of `rule42_differentiable` is exact: if `rule42` holds, so does the condition. -/
theorem rule42_differentiable_necessary (K : PowerCalc I P) (ic : InvCalc I) (he : ∀ u,
    I.fnDefined .arcsin u → 1 - u ^ 2 ≠ 0)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" rule42.conditions rule42.body rule42.result rule42.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rule42.conditions, CondF I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arcsin (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arcsin (.fn
        "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args
        [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := shared_defined H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rule42, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arcsin) (I.ext.fn "u" [t]) := by tauto
  exact (ic.arcsin _ hf (he _ hf)).differentiableAt.comp t hu

theorem rule42_differentiable_v2fractional_complex : CRule.HoldsFX rule42_differentiable.heads
    rule42_differentiable .complex :=
  ⟨by simp [Supported, rule42_differentiable.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rule42_differentiable_by_parts (.complexWith E) (InvCalc.complexWith E) (fun _ h =>
        Complex.slitPlane_ne_zero h) (.arcsinComplex E)
      (readsDerivative_complex (by simp [rule42_differentiable.heads]) hE)
      (readsDifferentiable_complex (by simp [rule42_differentiable.heads]) hE)⟩

/-- `rule43` where the inner function is differentiable. -/
def rule43_differentiable : CRule := {rule43 with
  id := rule43.id ++ "_differentiable"
  conditions := rule43.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arccos (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def rule43_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule43_differentiable_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (he : ∀ u,
    I.fnDefined .arccos u → 1 - u ^ 2 ≠ 0)
    (hi : Invertible (I.fn .arccos) (I.fnDefined .arccos))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" rule43_differentiable.conditions rule43_differentiable.body
        rule43_differentiable.result rule43_differentiable.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.fn "u" (.args [(.var "x")]))))))
    (V' := derivative% {rule43 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.fn "u" (.args
          [(.var "x")])))))
      integrals := []})
    (T := (.app2 .mul (.var "b") (.var "I2")))
    (T' := derivative% {rule43 with
      result := (.app2 .mul (.var "b") (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rule43_differentiable, rule43, List.cons_append, List.nil_append, Conds, CondVal,
      CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ (I.fnDefined .arccos) (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.inner hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arccos) (I.ext.fn "u" [x]) := by tauto
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  obtain ⟨s, o⟩ := FnDeriv.arccos ic hf (he _ hf) rfl
  have h0 := L.root_ne hr (he _ hf)
  have e1 : 1 - I.ext.fn "u" [x] ^ 2 = 1 + -1 * I.ext.fn "u" [x] ^ 2 := by ring
  have e2 : 1 + -I.ext.fn "u" [x] ^ 2 = 1 + -1 * I.ext.fn "u" [x] ^ 2 := by ring
  rw [e1] at hr h0
  have k3 := k1.1
  have k4 := k1.2
  try have k5 := k2.1
  try have k6 := k2.2
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (simp only [e2]; ring1)
    | (simp only [e2]; tauto)

/-- The condition of `rule43_differentiable` is exact: if `rule43` holds, so does the condition. -/
theorem rule43_differentiable_necessary (K : PowerCalc I P) (ic : InvCalc I) (he : ∀ u,
    I.fnDefined .arccos u → 1 - u ^ 2 ≠ 0)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" rule43.conditions rule43.body rule43.result rule43.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rule43.conditions, CondF I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arccos (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arccos (.fn
        "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args
        [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := shared_defined H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rule43, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arccos) (I.ext.fn "u" [t]) := by tauto
  exact (ic.arccos _ ((ic.arccos_iff _).1 hf) (he _ hf)).differentiableAt.comp t hu

theorem rule43_differentiable_v2fractional_complex : CRule.HoldsFX rule43_differentiable.heads
    rule43_differentiable .complex :=
  ⟨by simp [Supported, rule43_differentiable.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rule43_differentiable_by_parts (.complexWith E) (InvCalc.complexWith E) (fun _ h =>
        Complex.slitPlane_ne_zero h) (.arccosComplex E)
      (readsDerivative_complex (by simp [rule43_differentiable.heads]) hE)
      (readsDifferentiable_complex (by simp [rule43_differentiable.heads]) hE)⟩

/-- `listRule42` where the inner function is differentiable. -/
def listRule42_differentiable : CRule := {listRule42 with
  id := listRule42.id ++ "_differentiable"
  conditions := listRule42.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arcsin (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def listRule42_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem listRule42_differentiable_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (he : ∀ u,
    I.fnDefined .arcsin u → 1 - u ^ 2 ≠ 0)
    (hi : Invertible (I.fn .arcsin) (I.fnDefined .arcsin))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" listRule42_differentiable.conditions
        listRule42_differentiable.body listRule42_differentiable.result
        listRule42_differentiable.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.fn "u" (.args [(.var "x")]))))))
    (V' := derivative% {listRule42 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.fn "u" (.args
          [(.var "x")])))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2")))
    (T' := derivative% {listRule42 with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [listRule42_differentiable, listRule42, List.cons_append, List.nil_append, Conds,
      CondVal, CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ (I.fnDefined .arcsin) (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.inner hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arcsin) (I.ext.fn "u" [x]) := by tauto
  have hr := ic.arcsin_root _ hf
  obtain ⟨s, o⟩ := FnDeriv.arcsin ic hf (he _ hf) rfl
  have h0 := L.root_ne hr (he _ hf)
  have e1 : 1 - I.ext.fn "u" [x] ^ 2 = 1 + -1 * I.ext.fn "u" [x] ^ 2 := by ring
  have e2 : 1 + -I.ext.fn "u" [x] ^ 2 = 1 + -1 * I.ext.fn "u" [x] ^ 2 := by ring
  rw [e1] at hr h0
  have k3 := k1.1
  have k4 := k1.2
  try have k5 := k2.1
  try have k6 := k2.2
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (simp only [e2]; ring1)
    | (simp only [e2]; tauto)

/-- The condition of `listRule42_differentiable` is exact: if `listRule42` holds, so does the
    condition. -/
theorem listRule42_differentiable_necessary (K : PowerCalc I P) (ic : InvCalc I) (he : ∀ u,
    I.fnDefined .arcsin u → 1 - u ^ 2 ≠ 0)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" listRule42.conditions listRule42.body listRule42.result
        listRule42.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ listRule42.conditions, CondF I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arcsin (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arcsin (.fn
        "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args
        [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := shared_defined H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [listRule42, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
          DefinedF,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arcsin) (I.ext.fn "u" [t]) := by tauto
  exact (ic.arcsin _ hf (he _ hf)).differentiableAt.comp t hu

theorem listRule42_differentiable_v2fractional_complex : CRule.HoldsFX
    listRule42_differentiable.heads listRule42_differentiable .complex :=
  ⟨by simp [Supported, listRule42_differentiable.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    listRule42_differentiable_by_parts (.complexWith E) (InvCalc.complexWith E) (fun _ h =>
        Complex.slitPlane_ne_zero h) (.arcsinComplex E)
      (readsDerivative_complex (by simp [listRule42_differentiable.heads]) hE)
      (readsDifferentiable_complex (by simp [listRule42_differentiable.heads]) hE)⟩

/-- `listRule43` where the inner function is differentiable. -/
def listRule43_differentiable : CRule := {listRule43 with
  id := listRule43.id ++ "_differentiable"
  conditions := listRule43.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arccos (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def listRule43_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem listRule43_differentiable_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (he : ∀ u,
    I.fnDefined .arccos u → 1 - u ^ 2 ≠ 0)
    (hi : Invertible (I.fn .arccos) (I.fnDefined .arccos))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" listRule43_differentiable.conditions
        listRule43_differentiable.body listRule43_differentiable.result
        listRule43_differentiable.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.fn "u" (.args [(.var "x")]))))))
    (V' := derivative% {listRule43 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.fn "u" (.args
          [(.var "x")])))))
      integrals := []})
    (T := (.app2 .mul (.var "b") (.var "I2")))
    (T' := derivative% {listRule43 with
      result := (.app2 .mul (.var "b") (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [listRule43_differentiable, listRule43, List.cons_append, List.nil_append, Conds,
      CondVal, CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ (I.fnDefined .arccos) (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.inner hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arccos) (I.ext.fn "u" [x]) := by tauto
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  obtain ⟨s, o⟩ := FnDeriv.arccos ic hf (he _ hf) rfl
  have h0 := L.root_ne hr (he _ hf)
  have e1 : 1 - I.ext.fn "u" [x] ^ 2 = 1 + -1 * I.ext.fn "u" [x] ^ 2 := by ring
  have e2 : 1 + -I.ext.fn "u" [x] ^ 2 = 1 + -1 * I.ext.fn "u" [x] ^ 2 := by ring
  rw [e1] at hr h0
  have k3 := k1.1
  have k4 := k1.2
  try have k5 := k2.1
  try have k6 := k2.2
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (simp only [e2]; ring1)
    | (simp only [e2]; tauto)

/-- The condition of `listRule43_differentiable` is exact: if `listRule43` holds, so does the
    condition. -/
theorem listRule43_differentiable_necessary (K : PowerCalc I P) (ic : InvCalc I) (he : ∀ u,
    I.fnDefined .arccos u → 1 - u ^ 2 ≠ 0)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" listRule43.conditions listRule43.body listRule43.result
        listRule43.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ listRule43.conditions, CondF I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arccos (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arccos (.fn
        "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args
        [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := shared_defined H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [listRule43, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
          DefinedF,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arccos) (I.ext.fn "u" [t]) := by tauto
  exact (ic.arccos _ ((ic.arccos_iff _).1 hf) (he _ hf)).differentiableAt.comp t hu

theorem listRule43_differentiable_v2fractional_complex : CRule.HoldsFX
    listRule43_differentiable.heads listRule43_differentiable .complex :=
  ⟨by simp [Supported, listRule43_differentiable.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    listRule43_differentiable_by_parts (.complexWith E) (InvCalc.complexWith E) (fun _ h =>
        Complex.slitPlane_ne_zero h) (.arccosComplex E)
      (readsDerivative_complex (by simp [listRule43_differentiable.heads]) hE)
      (readsDifferentiable_complex (by simp [listRule43_differentiable.heads]) hE)⟩

end

end OSR.Rubi.S5_1_6
