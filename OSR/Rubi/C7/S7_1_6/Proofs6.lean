module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_1_6.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.6: proofs by parts with an arbitrary inner function (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_1_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule19` where the inner function is differentiable. -/
def rule19_differentiable : CRule := {rule19 with
  id := rule19.id ++ "_differentiable"
  conditions := rule19.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arcsinh (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def rule19_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule19_differentiable_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I)
    (hi : Invertible (I.fn .arcsinh) (I.fnDefined .arcsinh))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" rule19_differentiable.conditions rule19_differentiable.body
        rule19_differentiable.result rule19_differentiable.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.fn "u" (.args [(.var "x")]))))))
    (V' := derivative% {rule19 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.fn "u" (.args
          [(.var "x")])))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2"))))
    (T' := derivative% {rule19 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rule19_differentiable, rule19, List.cons_append, List.nil_append, Conds, CondVal,
      CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ (I.fnDefined .arcsinh) (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.inner hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arcsinh) (I.ext.fn "u" [x]) := by tauto
  have hr := ic.arcsinh_root _ hf
  obtain ⟨hr1, hr2⟩ := hr
  have h0 := L.root_ne hr1 hr2
  obtain ⟨s, o⟩ := FnDeriv.arcsinh ic hf rfl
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

/-- The condition of `rule19_differentiable` is exact: if `rule19` holds, so does the condition. -/
theorem rule19_differentiable_necessary (K : PowerCalc I P) (ic : InvCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rule19.conditions, CondF I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arcsinh (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arcsinh (.fn
        "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args
        [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := shared_defined H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rule19, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arcsinh) (I.ext.fn "u" [t]) := by tauto
  exact (ic.arcsinh _ hf).differentiableAt.comp t hu

theorem rule19_differentiable_v2fractional_real : CRule.HoldsFX rule19_differentiable.heads
    rule19_differentiable .real :=
  ⟨by simp [Supported, rule19_differentiable.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rule19_differentiable_by_parts (.realWith E) (InvCalc.realWith E)  (.arcsinhReal E)
      (readsDerivative_real (by simp [rule19_differentiable.heads]) hE)
      (readsDifferentiable_real (by simp [rule19_differentiable.heads]) hE)⟩

theorem rule19_differentiable_v2fractional_complex : CRule.HoldsFX rule19_differentiable.heads
    rule19_differentiable .complex :=
  ⟨by simp [Supported, rule19_differentiable.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rule19_differentiable_by_parts (.complexWith E) (InvCalc.complexWith E)  (.arcsinhComplex E)
      (readsDerivative_complex (by simp [rule19_differentiable.heads]) hE)
      (readsDifferentiable_complex (by simp [rule19_differentiable.heads]) hE)⟩

/-- `listRule21` where the inner function is differentiable. -/
def listRule21_differentiable : CRule := {listRule21 with
  id := listRule21.id ++ "_differentiable"
  conditions := listRule21.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arcsinh (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def listRule21_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem listRule21_differentiable_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I)
    (hi : Invertible (I.fn .arcsinh) (I.fnDefined .arcsinh))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" listRule21_differentiable.conditions
        listRule21_differentiable.body listRule21_differentiable.result
        listRule21_differentiable.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.fn "u" (.args [(.var "x")]))))))
    (V' := derivative% {listRule21 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.fn "u" (.args
          [(.var "x")])))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2")))
    (T' := derivative% {listRule21 with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [listRule21_differentiable, listRule21, List.cons_append, List.nil_append, Conds,
      CondVal, CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ (I.fnDefined .arcsinh) (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.inner hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arcsinh) (I.ext.fn "u" [x]) := by tauto
  have hr := ic.arcsinh_root _ hf
  obtain ⟨hr1, hr2⟩ := hr
  have h0 := L.root_ne hr1 hr2
  obtain ⟨s, o⟩ := FnDeriv.arcsinh ic hf rfl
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

/-- The condition of `listRule21_differentiable` is exact: if `listRule21` holds, so does the
    condition. -/
theorem listRule21_differentiable_necessary (K : PowerCalc I P) (ic : InvCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" listRule21.conditions listRule21.body listRule21.result
        listRule21.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ listRule21.conditions, CondF I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arcsinh (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arcsinh (.fn
        "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args
        [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := shared_defined H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [listRule21, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
          DefinedF,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arcsinh) (I.ext.fn "u" [t]) := by tauto
  exact (ic.arcsinh _ hf).differentiableAt.comp t hu

theorem listRule21_differentiable_v2fractional_real : CRule.HoldsFX
    listRule21_differentiable.heads listRule21_differentiable .real :=
  ⟨by simp [Supported, listRule21_differentiable.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    listRule21_differentiable_by_parts (.realWith E) (InvCalc.realWith E)  (.arcsinhReal E)
      (readsDerivative_real (by simp [listRule21_differentiable.heads]) hE)
      (readsDifferentiable_real (by simp [listRule21_differentiable.heads]) hE)⟩

theorem listRule21_differentiable_v2fractional_complex : CRule.HoldsFX
    listRule21_differentiable.heads listRule21_differentiable .complex :=
  ⟨by simp [Supported, listRule21_differentiable.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    listRule21_differentiable_by_parts (.complexWith E) (InvCalc.complexWith E)  (.arcsinhComplex E)
      (readsDerivative_complex (by simp [listRule21_differentiable.heads]) hE)
      (readsDifferentiable_complex (by simp [listRule21_differentiable.heads]) hE)⟩

end

end OSR.Rubi.S7_1_6
