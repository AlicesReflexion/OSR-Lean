module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_2_6.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.6: proofs by parts with an arbitrary inner function (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_2_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule24` where the inner function is differentiable. -/
def rule24_differentiable : CRule := {rule24 with
  id := rule24.id ++ "_differentiable"
  conditions := rule24.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arccosh (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def rule24_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule24_differentiable_by_parts [CharZero 𝕜] (L : Laws I P) (hc' : CoshCalc I) (he : ∀ u,
    I.fnDefined .arccosh u → -1 + u ≠ 0)
    (hi : Invertible (I.fn .arccosh) (I.fnDefined .arccosh))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" rule24_differentiable.conditions rule24_differentiable.body
        rule24_differentiable.result rule24_differentiable.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.fn "u" (.args [(.var "x")]))))))
    (V' := derivative% {rule24 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.fn "u" (.args
          [(.var "x")])))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2"))))
    (T' := derivative% {rule24 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rule24_differentiable, rule24, List.cons_append, List.nil_append, Conds, CondVal,
      CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ (I.fnDefined .arccosh) (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.inner hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arccosh) (I.ext.fn "u" [x]) := by tauto
  obtain ⟨hr1, hr2, hr3⟩ := hc'.root _ hf
  have h0 := mul_ne_zero (L.root_ne hr1 (he _ hf)) (L.root_ne hr2 hr3)
  obtain ⟨s, o⟩ := FnDeriv.arccosh hc' hf (he _ hf) rfl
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

/-- The condition of `rule24_differentiable` is exact: if `rule24` holds, so does the condition. -/
theorem rule24_differentiable_necessary (K : PowerCalc I P) (hc' : CoshCalc I) (he : ∀ u,
    I.fnDefined .arccosh u → -1 + u ≠ 0)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" rule24.conditions rule24.body rule24.result rule24.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rule24.conditions, CondF I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arccosh (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arccosh (.fn
        "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args
        [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := shared_defined H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rule24, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arccosh) (I.ext.fn "u" [t]) := by tauto
  exact (hc'.arccosh _ hf (he _ hf)).differentiableAt.comp t hu

theorem rule24_differentiable_v2fractional_complex : CRule.HoldsFX rule24_differentiable.heads
    rule24_differentiable .complex :=
  ⟨by simp [Supported, rule24_differentiable.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rule24_differentiable_by_parts (.complexWith E) (CoshCalc.complexWith E) (fun u h => fun h0 =>
        Complex.slitPlane_ne_zero h (by linear_combination h0)) (.arccoshComplex E)
      (readsDerivative_complex (by simp [rule24_differentiable.heads]) hE)
      (readsDifferentiable_complex (by simp [rule24_differentiable.heads]) hE)⟩

/-- `listRule26` where the inner function is differentiable. -/
def listRule26_differentiable : CRule := {listRule26 with
  id := listRule26.id ++ "_differentiable"
  conditions := listRule26.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arccosh (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def listRule26_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem listRule26_differentiable_by_parts [CharZero 𝕜] (L : Laws I P) (hc' : CoshCalc I) (he : ∀
    u, I.fnDefined .arccosh u → -1 + u ≠ 0)
    (hi : Invertible (I.fn .arccosh) (I.fnDefined .arccosh))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" listRule26_differentiable.conditions
        listRule26_differentiable.body listRule26_differentiable.result
        listRule26_differentiable.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.fn "u" (.args [(.var "x")]))))))
    (V' := derivative% {listRule26 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.fn "u" (.args
          [(.var "x")])))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2")))
    (T' := derivative% {listRule26 with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [listRule26_differentiable, listRule26, List.cons_append, List.nil_append, Conds,
      CondVal, CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ (I.fnDefined .arccosh) (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.inner hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arccosh) (I.ext.fn "u" [x]) := by tauto
  obtain ⟨hr1, hr2, hr3⟩ := hc'.root _ hf
  have h0 := mul_ne_zero (L.root_ne hr1 (he _ hf)) (L.root_ne hr2 hr3)
  obtain ⟨s, o⟩ := FnDeriv.arccosh hc' hf (he _ hf) rfl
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

/-- The condition of `listRule26_differentiable` is exact: if `listRule26` holds, so does the
    condition. -/
theorem listRule26_differentiable_necessary (K : PowerCalc I P) (hc' : CoshCalc I) (he : ∀ u,
    I.fnDefined .arccosh u → -1 + u ≠ 0)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" listRule26.conditions listRule26.body listRule26.result
        listRule26.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ listRule26.conditions, CondF I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arccosh (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arccosh (.fn
        "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args
        [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := shared_defined H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [listRule26, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
          DefinedF,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arccosh) (I.ext.fn "u" [t]) := by tauto
  exact (hc'.arccosh _ hf (he _ hf)).differentiableAt.comp t hu

theorem listRule26_differentiable_v2fractional_complex : CRule.HoldsFX
    listRule26_differentiable.heads listRule26_differentiable .complex :=
  ⟨by simp [Supported, listRule26_differentiable.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    listRule26_differentiable_by_parts (.complexWith E) (CoshCalc.complexWith E) (fun u h => fun
        h0 => Complex.slitPlane_ne_zero h (by linear_combination h0)) (.arccoshComplex E)
      (readsDerivative_complex (by simp [listRule26_differentiable.heads]) hE)
      (readsDifferentiable_complex (by simp [listRule26_differentiable.heads]) hE)⟩

end

end OSR.Rubi.S7_2_6
