module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_3_7.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.7: proofs by parts with an arbitrary inner function (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule71` where the inner function is differentiable. -/
def rule71_differentiable : CRule := {rule71 with
  id := rule71.id ++ "_differentiable"
  conditions := rule71.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctanh (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def rule71_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule71_differentiable_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I)
    (hi : Invertible (I.fn .arctanh) (I.fnDefined .arctanh))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" rule71_differentiable.conditions rule71_differentiable.body
        rule71_differentiable.result rule71_differentiable.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.fn "u" (.args [(.var "x")]))))))
    (V' := derivative% {rule71 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.fn "u" (.args
          [(.var "x")])))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2"))))
    (T' := derivative% {rule71 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rule71_differentiable, rule71, List.cons_append, List.nil_append, Conds, CondVal,
      CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ (I.fnDefined .arctanh) (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.inner hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arctanh) (I.ext.fn "u" [x]) := by tauto
  obtain ⟨s, o⟩ := FnDeriv.arctanh ic hf rfl
  have h0 : 1 + -1 * I.ext.fn "u" [x] ^ 2 ≠ 0 := fun h => ic.arctanh_ne _ hf (by
      linear_combination h)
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

/-- The condition of `rule71_differentiable` is exact: if `rule71` holds, so does the condition. -/
theorem rule71_differentiable_necessary (K : PowerCalc I P) (ic : InvCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" rule71.conditions rule71.body rule71.result rule71.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rule71.conditions, CondF I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctanh (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctanh (.fn
        "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args
        [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := shared_defined H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rule71, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arctanh) (I.ext.fn "u" [t]) := by tauto
  exact (ic.arctanh _ hf).differentiableAt.comp t hu

theorem rule71_differentiable_v2fractional_real : CRule.HoldsFX rule71_differentiable.heads
    rule71_differentiable .real :=
  ⟨by simp [Supported, rule71_differentiable.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rule71_differentiable_by_parts (.realWith E) (InvCalc.realWith E)  (.arctanhReal E)
      (readsDerivative_real (by simp [rule71_differentiable.heads]) hE)
      (readsDifferentiable_real (by simp [rule71_differentiable.heads]) hE)⟩

theorem rule71_differentiable_v2fractional_complex : CRule.HoldsFX rule71_differentiable.heads
    rule71_differentiable .complex :=
  ⟨by simp [Supported, rule71_differentiable.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rule71_differentiable_by_parts (.complexWith E) (InvCalc.complexWith E)  (.arctanhComplex E)
      (readsDerivative_complex (by simp [rule71_differentiable.heads]) hE)
      (readsDifferentiable_complex (by simp [rule71_differentiable.heads]) hE)⟩

/-- `rule72` where the inner function is differentiable. -/
def rule72_differentiable : CRule := {rule72 with
  id := rule72.id ++ "_differentiable"
  conditions := rule72.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctanh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn
      "v" (.args [(.var "x")]))))]) (.args [])]}

noncomputable def rule72_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule72_differentiable_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I)
    (hi : Invertible (I.fn .arctanh) (I.fnDefined .arctanh))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" rule72_differentiable.conditions rule72_differentiable.body
        rule72_differentiable.result rule72_differentiable.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
    (V' := derivative% {rule72 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.fn "u"
          (.args [(.var "x")])) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2"))))
    (T' := derivative% {rule72 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rule72_differentiable, rule72, List.cons_append, List.nil_append, Conds, CondVal,
      CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hF hN hz ⊢
  have e0 : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  simp only [e0, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_one] at hc
  have hN' : ∀ᶠ v in 𝓝 x, (I.ext.fnDefined "u" [v] ∧ I.ext.fn "u" [v] ≠ 0) ∧ (I.fnDefined
      .arctanh) (I.ext.fn "u" [v])⁻¹ :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.inner_inv hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arctanh) ((I.ext.fn "u" [x])⁻¹) := by tauto
  obtain ⟨s, o⟩ := FnDeriv.arctanh ic hf rfl
  have hu0 : I.ext.fn "u" [x] ≠ 0 := by tauto
  have h0 : 1 + -1 * I.ext.fn "u" [x] ^ 2 ≠ 0 := by
    intro h
    refine (show 1 - (I.ext.fn "u" [x])⁻¹ ^ 2 ≠ 0 from ic.arctanh_ne _ hf) ?_
    field_simp
    linear_combination -1 * h
  have e1 : (1 + -(I.ext.fn "u" [x])⁻¹ ^ 2)⁻¹ * (-1 * (I.ext.fn "u" [x] ^ 2)⁻¹) = (1 + -1 *
      I.ext.fn "u" [x] ^ 2)⁻¹ := by
    have h1 : I.ext.fn "u" [x] ^ 2 - 1 ≠ 0 := fun h => h0 (by linear_combination -1 * h)
    rw [show 1 + -(I.ext.fn "u" [x])⁻¹ ^ 2 = (I.ext.fn "u" [x] ^ 2 - 1) * (I.ext.fn "u" [x] ^ 2)⁻¹
        by
      field_simp
      try ring, show 1 + -1 * I.ext.fn "u" [x] ^ 2 = -(I.ext.fn "u" [x] ^ 2 - 1) by ring]
    field_simp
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
    | linear_combination env "b" * y * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u"
        [v]] [x] * e1

/-- The condition of `rule72_differentiable` is exact: if `rule72` holds, so does the condition. -/
theorem rule72_differentiable_necessary (K : PowerCalc I P) (ic : InvCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" rule72.conditions rule72.body rule72.result rule72.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rule72.conditions, CondF I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctanh (.pow (.fn "u" (.args
        [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctanh (.pow
        (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
        "x")]))))]) (.args [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := shared_defined H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rule72, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
        K.pow_neg_one, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arctanh) (I.ext.fn "u" [t])⁻¹ := by tauto
  exact (ic.arctanh _ hf).differentiableAt.comp t (hu.fun_inv (by tauto))

theorem rule72_differentiable_v2fractional_real : CRule.HoldsFX rule72_differentiable.heads
    rule72_differentiable .real :=
  ⟨by simp [Supported, rule72_differentiable.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rule72_differentiable_by_parts (.realWith E) (InvCalc.realWith E)  (.arctanhReal E)
      (readsDerivative_real (by simp [rule72_differentiable.heads]) hE)
      (readsDifferentiable_real (by simp [rule72_differentiable.heads]) hE)⟩

theorem rule72_differentiable_v2fractional_complex : CRule.HoldsFX rule72_differentiable.heads
    rule72_differentiable .complex :=
  ⟨by simp [Supported, rule72_differentiable.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rule72_differentiable_by_parts (.complexWith E) (InvCalc.complexWith E)  (.arctanhComplex E)
      (readsDerivative_complex (by simp [rule72_differentiable.heads]) hE)
      (readsDifferentiable_complex (by simp [rule72_differentiable.heads]) hE)⟩

/-- `listRule71` where the inner function is differentiable. -/
def listRule71_differentiable : CRule := {listRule71 with
  id := listRule71.id ++ "_differentiable"
  conditions := listRule71.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctanh (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def listRule71_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem listRule71_differentiable_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I)
    (hi : Invertible (I.fn .arctanh) (I.fnDefined .arctanh))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" listRule71_differentiable.conditions
        listRule71_differentiable.body listRule71_differentiable.result
        listRule71_differentiable.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.fn "u" (.args [(.var "x")]))))))
    (V' := derivative% {listRule71 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.fn "u" (.args
          [(.var "x")])))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2")))
    (T' := derivative% {listRule71 with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [listRule71_differentiable, listRule71, List.cons_append, List.nil_append, Conds,
      CondVal, CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ (I.fnDefined .arctanh) (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.inner hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arctanh) (I.ext.fn "u" [x]) := by tauto
  obtain ⟨s, o⟩ := FnDeriv.arctanh ic hf rfl
  have h0 : 1 + -1 * I.ext.fn "u" [x] ^ 2 ≠ 0 := fun h => ic.arctanh_ne _ hf (by
      linear_combination h)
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

/-- The condition of `listRule71_differentiable` is exact: if `listRule71` holds, so does the
    condition. -/
theorem listRule71_differentiable_necessary (K : PowerCalc I P) (ic : InvCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" listRule71.conditions listRule71.body listRule71.result
        listRule71.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ listRule71.conditions, CondF I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctanh (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctanh (.fn
        "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args
        [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := shared_defined H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [listRule71, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
          DefinedF,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arctanh) (I.ext.fn "u" [t]) := by tauto
  exact (ic.arctanh _ hf).differentiableAt.comp t hu

theorem listRule71_differentiable_v2fractional_real : CRule.HoldsFX
    listRule71_differentiable.heads listRule71_differentiable .real :=
  ⟨by simp [Supported, listRule71_differentiable.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    listRule71_differentiable_by_parts (.realWith E) (InvCalc.realWith E)  (.arctanhReal E)
      (readsDerivative_real (by simp [listRule71_differentiable.heads]) hE)
      (readsDifferentiable_real (by simp [listRule71_differentiable.heads]) hE)⟩

theorem listRule71_differentiable_v2fractional_complex : CRule.HoldsFX
    listRule71_differentiable.heads listRule71_differentiable .complex :=
  ⟨by simp [Supported, listRule71_differentiable.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    listRule71_differentiable_by_parts (.complexWith E) (InvCalc.complexWith E)  (.arctanhComplex E)
      (readsDerivative_complex (by simp [listRule71_differentiable.heads]) hE)
      (readsDifferentiable_complex (by simp [listRule71_differentiable.heads]) hE)⟩

/-- `listRule72` where the inner function is differentiable. -/
def listRule72_differentiable : CRule := {listRule72 with
  id := listRule72.id ++ "_differentiable"
  conditions := listRule72.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctanh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn
      "v" (.args [(.var "x")]))))]) (.args [])]}

noncomputable def listRule72_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem listRule72_differentiable_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I)
    (hi : Invertible (I.fn .arctanh) (I.fnDefined .arctanh))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" listRule72_differentiable.conditions
        listRule72_differentiable.body listRule72_differentiable.result
        listRule72_differentiable.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
    (V' := derivative% {listRule72 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.fn "u"
          (.args [(.var "x")])) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2")))
    (T' := derivative% {listRule72 with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [listRule72_differentiable, listRule72, List.cons_append, List.nil_append, Conds,
      CondVal, CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hF hN hz ⊢
  have e0 : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  simp only [e0, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_one] at hc
  have hN' : ∀ᶠ v in 𝓝 x, (I.ext.fnDefined "u" [v] ∧ I.ext.fn "u" [v] ≠ 0) ∧ (I.fnDefined
      .arctanh) (I.ext.fn "u" [v])⁻¹ :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.inner_inv hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : (I.fnDefined .arctanh) ((I.ext.fn "u" [x])⁻¹) := by tauto
  obtain ⟨s, o⟩ := FnDeriv.arctanh ic hf rfl
  have hu0 : I.ext.fn "u" [x] ≠ 0 := by tauto
  have h0 : 1 + -1 * I.ext.fn "u" [x] ^ 2 ≠ 0 := by
    intro h
    refine (show 1 - (I.ext.fn "u" [x])⁻¹ ^ 2 ≠ 0 from ic.arctanh_ne _ hf) ?_
    field_simp
    linear_combination -1 * h
  have e1 : (1 + -(I.ext.fn "u" [x])⁻¹ ^ 2)⁻¹ * (-1 * (I.ext.fn "u" [x] ^ 2)⁻¹) = (1 + -1 *
      I.ext.fn "u" [x] ^ 2)⁻¹ := by
    have h1 : I.ext.fn "u" [x] ^ 2 - 1 ≠ 0 := fun h => h0 (by linear_combination -1 * h)
    rw [show 1 + -(I.ext.fn "u" [x])⁻¹ ^ 2 = (I.ext.fn "u" [x] ^ 2 - 1) * (I.ext.fn "u" [x] ^ 2)⁻¹
        by
      field_simp
      try ring, show 1 + -1 * I.ext.fn "u" [x] ^ 2 = -(I.ext.fn "u" [x] ^ 2 - 1) by ring]
    field_simp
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
    | linear_combination env "b" * y * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u"
        [v]] [x] * e1

/-- The condition of `listRule72_differentiable` is exact: if `listRule72` holds, so does the
    condition. -/
theorem listRule72_differentiable_necessary (K : PowerCalc I P) (ic : InvCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" listRule72.conditions listRule72.body listRule72.result
        listRule72.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ listRule72.conditions, CondF I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctanh (.pow (.fn "u" (.args
        [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctanh (.pow
        (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
        "x")]))))]) (.args [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := shared_defined H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [listRule72, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
          DefinedF,
        K.pow_neg_one, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : (I.fnDefined .arctanh) (I.ext.fn "u" [t])⁻¹ := by tauto
  exact (ic.arctanh _ hf).differentiableAt.comp t (hu.fun_inv (by tauto))

theorem listRule72_differentiable_v2fractional_real : CRule.HoldsFX
    listRule72_differentiable.heads listRule72_differentiable .real :=
  ⟨by simp [Supported, listRule72_differentiable.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    listRule72_differentiable_by_parts (.realWith E) (InvCalc.realWith E)  (.arctanhReal E)
      (readsDerivative_real (by simp [listRule72_differentiable.heads]) hE)
      (readsDifferentiable_real (by simp [listRule72_differentiable.heads]) hE)⟩

theorem listRule72_differentiable_v2fractional_complex : CRule.HoldsFX
    listRule72_differentiable.heads listRule72_differentiable .complex :=
  ⟨by simp [Supported, listRule72_differentiable.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    listRule72_differentiable_by_parts (.complexWith E) (InvCalc.complexWith E)  (.arctanhComplex E)
      (readsDerivative_complex (by simp [listRule72_differentiable.heads]) hE)
      (readsDifferentiable_complex (by simp [listRule72_differentiable.heads]) hE)⟩

end

end OSR.Rubi.S7_3_7
