module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_3_7.Stated2
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.ThreeIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: proofs by parts with an arbitrary inner function (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_3_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule74` where the inner function is differentiable. -/
def rule74_differentiable : CRule := {rule74 with
  id := rule74.id ++ "_differentiable"
  conditions := rule74.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn
      "v" (.args [(.var "x")]))))]) (.args [])]}

noncomputable def rule74_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule74_differentiable_by_parts [CharZero 𝕜] (L : Laws I P) (ac : ArctanCalc I)
    (hi : Invertible I.arctan I.arctanDefined)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" rule74_differentiable.conditions rule74_differentiable.body
        rule74_differentiable.result rule74_differentiable.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
    (V' := derivative% {rule74 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.fn "u" (.args
          [(.var "x")])) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.var "b") (.var "I2")))
    (T' := derivative% {rule74 with
      result := (.app2 .mul (.var "b") (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rule74_differentiable, rule74, List.cons_append, List.nil_append, Conds, CondVal,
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
  have hN' : ∀ᶠ v in 𝓝 x, (I.ext.fnDefined "u" [v] ∧ I.ext.fn "u" [v] ≠ 0) ∧ I.arctanDefined
      (I.ext.fn "u" [v])⁻¹ :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.inner_inv hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : I.arctanDefined ((I.ext.fn "u" [x])⁻¹) := by tauto
  obtain ⟨s, o⟩ := FnDeriv.arctan ac hf rfl
  have hu0 : I.ext.fn "u" [x] ≠ 0 := by tauto
  have h0 : 1 + I.ext.fn "u" [x] ^ 2 ≠ 0 := by
    intro h
    refine (show 1 + (I.ext.fn "u" [x])⁻¹ ^ 2 ≠ 0 from ac.ne _ hf) ?_
    field_simp
    linear_combination h
  have e1 : (1 + (I.ext.fn "u" [x])⁻¹ ^ 2)⁻¹ * (-1 * (I.ext.fn "u" [x] ^ 2)⁻¹) = -1 * (1 +
      I.ext.fn "u" [x] ^ 2)⁻¹ := by
    have h1 : I.ext.fn "u" [x] ^ 2 + 1 ≠ 0 := fun h => h0 (by linear_combination h)
    rw [show 1 + (I.ext.fn "u" [x])⁻¹ ^ 2 = (I.ext.fn "u" [x] ^ 2 + 1) * (I.ext.fn "u" [x] ^ 2)⁻¹ by
      field_simp
      try ring, show 1 + I.ext.fn "u" [x] ^ 2 = (I.ext.fn "u" [x] ^ 2 + 1) by ring]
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

/-- The condition of `rule74_differentiable` is exact: if `rule74` holds, so does the condition. -/
theorem rule74_differentiable_necessary (K : PowerCalc I P) (ac : ArctanCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" rule74.conditions rule74.body rule74.result rule74.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rule74.conditions, CondF I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctan (.pow (.fn "u" (.args
        [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctan (.pow
        (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
        "x")]))))]) (.args [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := shared_defined H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rule74, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
        K.pow_neg_one, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : I.arctanDefined (I.ext.fn "u" [t])⁻¹ := by tauto
  exact (ac.arctan _ hf).differentiableAt.comp t (hu.fun_inv (by tauto))

theorem rule74_differentiable_v2fractional_real : CRule.HoldsFX rule74_differentiable.heads
    rule74_differentiable .real :=
  ⟨by simp [Supported, rule74_differentiable.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rule74_differentiable_by_parts (.realWith E) (ArctanCalc.realWith E)  (.arctanReal E)
      (readsDerivative_real (by simp [rule74_differentiable.heads]) hE)
      (readsDifferentiable_real (by simp [rule74_differentiable.heads]) hE)⟩

/-- `listRule76` where the inner function is differentiable. -/
def listRule76_differentiable : CRule := {listRule76 with
  id := listRule76.id ++ "_differentiable"
  conditions := listRule76.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctan (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def listRule76_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem listRule76_differentiable_by_parts [CharZero 𝕜] (L : Laws I P) (ac : ArctanCalc I)
    (hi : Invertible I.arctan I.arctanDefined)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" listRule76_differentiable.conditions
        listRule76_differentiable.body listRule76_differentiable.result
        listRule76_differentiable.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.fn "u" (.args [(.var "x")]))))))
    (V' := derivative% {listRule76 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.fn "u" (.args
          [(.var "x")])))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2")))
    (T' := derivative% {listRule76 with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [listRule76_differentiable, listRule76, List.cons_append, List.nil_append, Conds,
      CondVal, CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ I.arctanDefined (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.inner hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : I.arctanDefined (I.ext.fn "u" [x]) := by tauto
  obtain ⟨s, o⟩ := FnDeriv.arctan ac hf rfl
  have h0 : 1 + I.ext.fn "u" [x] ^ 2 ≠ 0 := fun h => ac.ne _ hf (by linear_combination h)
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

/-- The condition of `listRule76_differentiable` is exact: if `listRule76` holds, so does the
    condition. -/
theorem listRule76_differentiable_necessary (K : PowerCalc I P) (ac : ArctanCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" listRule76.conditions listRule76.body listRule76.result
        listRule76.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ listRule76.conditions, CondF I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctan (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctan (.fn
        "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args
        [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := shared_defined H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [listRule76, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
          DefinedF,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : I.arctanDefined (I.ext.fn "u" [t]) := by tauto
  exact (ac.arctan _ hf).differentiableAt.comp t hu

theorem listRule76_differentiable_v2fractional_real : CRule.HoldsFX
    listRule76_differentiable.heads listRule76_differentiable .real :=
  ⟨by simp [Supported, listRule76_differentiable.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    listRule76_differentiable_by_parts (.realWith E) (ArctanCalc.realWith E)  (.arctanReal E)
      (readsDerivative_real (by simp [listRule76_differentiable.heads]) hE)
      (readsDifferentiable_real (by simp [listRule76_differentiable.heads]) hE)⟩

/-- `listRule77` where the inner function is differentiable. -/
def listRule77_differentiable : CRule := {listRule77 with
  id := listRule77.id ++ "_differentiable"
  conditions := listRule77.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn
      "v" (.args [(.var "x")]))))]) (.args [])]}

noncomputable def listRule77_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem listRule77_differentiable_by_parts [CharZero 𝕜] (L : Laws I P) (ac : ArctanCalc I)
    (hi : Invertible I.arctan I.arctanDefined)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" listRule77_differentiable.conditions
        listRule77_differentiable.body listRule77_differentiable.result
        listRule77_differentiable.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
    (V' := derivative% {listRule77 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.fn "u" (.args
          [(.var "x")])) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.var "b") (.var "I2")))
    (T' := derivative% {listRule77 with
      result := (.app2 .mul (.var "b") (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [listRule77_differentiable, listRule77, List.cons_append, List.nil_append, Conds,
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
  have hN' : ∀ᶠ v in 𝓝 x, (I.ext.fnDefined "u" [v] ∧ I.ext.fn "u" [v] ≠ 0) ∧ I.arctanDefined
      (I.ext.fn "u" [v])⁻¹ :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.inner_inv hi hN' ((((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : I.arctanDefined ((I.ext.fn "u" [x])⁻¹) := by tauto
  obtain ⟨s, o⟩ := FnDeriv.arctan ac hf rfl
  have hu0 : I.ext.fn "u" [x] ≠ 0 := by tauto
  have h0 : 1 + I.ext.fn "u" [x] ^ 2 ≠ 0 := by
    intro h
    refine (show 1 + (I.ext.fn "u" [x])⁻¹ ^ 2 ≠ 0 from ac.ne _ hf) ?_
    field_simp
    linear_combination h
  have e1 : (1 + (I.ext.fn "u" [x])⁻¹ ^ 2)⁻¹ * (-1 * (I.ext.fn "u" [x] ^ 2)⁻¹) = -1 * (1 +
      I.ext.fn "u" [x] ^ 2)⁻¹ := by
    have h1 : I.ext.fn "u" [x] ^ 2 + 1 ≠ 0 := fun h => h0 (by linear_combination h)
    rw [show 1 + (I.ext.fn "u" [x])⁻¹ ^ 2 = (I.ext.fn "u" [x] ^ 2 + 1) * (I.ext.fn "u" [x] ^ 2)⁻¹ by
      field_simp
      try ring, show 1 + I.ext.fn "u" [x] ^ 2 = (I.ext.fn "u" [x] ^ 2 + 1) by ring]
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

/-- The condition of `listRule77_differentiable` is exact: if `listRule77` holds, so does the
    condition. -/
theorem listRule77_differentiable_necessary (K : PowerCalc I P) (ac : ArctanCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" listRule77.conditions listRule77.body listRule77.result
        listRule77.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ listRule77.conditions, CondF I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctan (.pow (.fn "u" (.args
        [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctan (.pow
        (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
        "x")]))))]) (.args [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := shared_defined H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [listRule77, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
          DefinedF,
        K.pow_neg_one, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : I.arctanDefined (I.ext.fn "u" [t])⁻¹ := by tauto
  exact (ac.arctan _ hf).differentiableAt.comp t (hu.fun_inv (by tauto))

theorem listRule77_differentiable_v2fractional_real : CRule.HoldsFX
    listRule77_differentiable.heads listRule77_differentiable .real :=
  ⟨by simp [Supported, listRule77_differentiable.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    listRule77_differentiable_by_parts (.realWith E) (ArctanCalc.realWith E)  (.arctanReal E)
      (readsDerivative_real (by simp [listRule77_differentiable.heads]) hE)
      (readsDifferentiable_real (by simp [listRule77_differentiable.heads]) hE)⟩

/-- `rule78` where the two inner functions are differentiable. -/
def rule78_differentiable : CRule := {rule78 with
  id := rule78.id ++ "_differentiable"
  conditions := rule78.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctan (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u"
      (.args [(.var "x")])) (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]) (.args []), .pred
      ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args [(.var
      "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan (.fn
      "v" (.args [(.var "x")]))))))]) (.args [])]}

noncomputable def rule78_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule78_differentiable_by_parts (L : Laws I P) (lc : LogCalc I) (ac : ArctanCalc I) (ha :
    Invertible I.arctan I.arctanDefined)
    (hb : Invertible I.ln I.lnDefined) (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" rule78_differentiable.conditions rule78_differentiable.body
        rule78_differentiable.result rule78_differentiable.integrals := by
  refine L.shared_three (V := .app2 .mul (.app1 .arctan (.fn "v" (.args [(.var "x")]))) (.app1 .ln
      (.fn "w" (.args [(.var "x")])))) (c₂ := -1) (c₃ := -1) (by decide)
    (fun ρ => by simp [val, Dom]) (fun ρ => by simp [val, Dom]) fun env hc x hN y => ?_
  simp only [rule78_differentiable, rule78, List.cons_append, List.nil_append, Conds, CondVal,
      CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hN ⊢
  have hN1 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "v" [v] ∧ I.arctanDefined (I.ext.fn "v" [v]) :=
    hN.mono fun v hv => by tauto
  have hN2 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2, -⟩ := rd.inner ha hN1 (((dd _).1 hc.1.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  obtain ⟨m1, m2, -⟩ := rd.inner hb hN2 (((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hx := hN.self_of_nhds
  have hA : I.arctanDefined (I.ext.fn "v" [x]) := by tauto
  have hB : I.lnDefined (I.ext.fn "w" [x]) := by tauto
  have dA := (ac.arctan _ hA).comp x k2
  have nA := ac.ne _ hA
  have dB := (lc.ln _ hB).comp x m2
  have nB := lc.ln_ne _ hB
  have k3 := k1.1
  have k4 := k1.2
  have m3 := m1.1
  have m4 := m1.2
  refine ⟨by tauto, by tauto, by ring, _, dA.mul dB, ?_⟩
  try simp only [Function.comp_apply]
  ring

/-- The conditions of `rule78_differentiable` are exact: if `rule78` holds, so do the conditions. -/
theorem rule78_differentiable_necessary (K : PowerCalc I P) (lc : LogCalc I) (ac : ArctanCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" rule78.conditions rule78.body rule78.result rule78.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rule78.conditions, CondF I P env c)
    (hsome₁ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctan (.fn "v" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn
        "w" (.args [(.var "x")]))))))]))
    (hsome₂ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan
        (.fn "v" (.args [(.var "x")]))))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctan (.fn
        "v" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
        (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]) (.args [])) ∧
      CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w"
          (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
          (.app1 .arctan (.fn "v" (.args [(.var "x")]))))))]) (.args [])) := by
  have key : ∀ t : 𝕜, (∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] ∧ I.ext.fnDefined "v" [v] ∧
      I.arctanDefined (I.ext.fn "v" [v]) ∧
      I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v])) →
      DifferentiableAt 𝕜 (fun v => I.ext.fn "v" [v]) t ∧
        DifferentiableAt 𝕜 (fun v => I.ext.fn "w" [v]) t := by
    intro t hN
    obtain ⟨Φ, h1⟩ := shared_defined_three H (by decide) env hc t
      (hN.mono fun v hv => by
        simp [rule78, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
            DefinedF,
          K.pow_neg_one] at hv ⊢
        tauto)
    have h1 := h1.self_of_nhds
    simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
      DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom] at h1
    tauto
  refine ⟨⟨trivial, hsome₁, (dd _).2 fun t hN => ?_⟩, trivial, hsome₂, (dd _).2 fun t hN => ?_⟩
  all_goals
    simp [-eventually_and, eval, evalArgs, Defined, DefinedArgs] at hN ⊢
    obtain ⟨hv1, hw1⟩ := key t (hN.mono fun v hv => by tauto)
    have hv := hN.self_of_nhds
  · have hf : I.arctanDefined (I.ext.fn "v" [t]) := by tauto
    exact (ac.arctan _ hf).differentiableAt.comp t hv1
  · have hf : I.lnDefined (I.ext.fn "w" [t]) := by tauto
    exact (lc.ln _ hf).differentiableAt.comp t hw1

theorem rule78_differentiable_v2fractional_real : CRule.HoldsFX rule78_differentiable.heads
    rule78_differentiable .real :=
  ⟨by simp [Supported, rule78_differentiable.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rule78_differentiable_by_parts (.realWith E) (LogCalc.realWith E) (ArctanCalc.realWith E)
        (.arctanReal E) (.lnReal E)
      (readsDerivative_real (by simp [rule78_differentiable.heads]) hE)
      (readsDifferentiable_real (by simp [rule78_differentiable.heads]) hE)⟩

/-- `rule79` where the two inner functions are differentiable. -/
def rule79_differentiable : CRule := {rule79 with
  id := rule79.id ++ "_differentiable"
  conditions := rule79.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0)
      (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn "w" (.args [(.var "x")]))))))])
      (.args []), .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w"
      (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
      (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))))))]) (.args [])]}

noncomputable def rule79_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule79_differentiable_by_parts (L : Laws I P) (lc : LogCalc I) (ac : ArctanCalc I) (ha :
    Invertible I.arctan I.arctanDefined)
    (hb : Invertible I.ln I.lnDefined) (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" rule79_differentiable.conditions rule79_differentiable.body
        rule79_differentiable.result rule79_differentiable.integrals := by
  refine L.shared_three (V := .app2 .mul (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int
      (-1)))) (.app1 .ln (.fn "w" (.args [(.var "x")])))) (c₂ := 1) (c₃ := -1) (by decide)
    (fun ρ => by simp [val, Dom]) (fun ρ => by simp [val, Dom]) fun env hc x hN y => ?_
  simp only [rule79_differentiable, rule79, List.cons_append, List.nil_append, Conds, CondVal,
      CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hN ⊢
  have e0 : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  simp only [e0, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_one] at hc
  have hN1 : ∀ᶠ v in 𝓝 x, (I.ext.fnDefined "v" [v] ∧ I.ext.fn "v" [v] ≠ 0) ∧ I.arctanDefined
      (I.ext.fn "v" [v])⁻¹ :=
    hN.mono fun v hv => by tauto
  have hN2 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2, -⟩ := rd.inner_inv ha hN1 (((dd _).1 hc.1.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  obtain ⟨m1, m2, -⟩ := rd.inner hb hN2 (((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hx := hN.self_of_nhds
  have hA : I.arctanDefined (I.ext.fn "v" [x])⁻¹ := by tauto
  have hB : I.lnDefined (I.ext.fn "w" [x]) := by tauto
  have h0 : I.ext.fn "v" [x] ≠ 0 := by tauto
  have nA : 1 + I.ext.fn "v" [x] ^ 2 ≠ 0 := by
    intro h
    refine ac.ne _ hA ?_
    field_simp
    linear_combination h
  have dA : HasDerivAt (fun v => I.arctan (I.ext.fn "v" [v])⁻¹)
      (-(1 + I.ext.fn "v" [x] ^ 2)⁻¹ * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v"
          [v]] [x]) x := by
    refine ((ac.arctan _ hA).comp x (k2.fun_inv h0)).congr_deriv ?_
    have h1 : I.ext.fn "v" [x] ^ 2 + 1 ≠ 0 := fun h => nA (by linear_combination h)
    rw [show 1 + (I.ext.fn "v" [x])⁻¹ ^ 2 =
      (I.ext.fn "v" [x] ^ 2 + 1) * (I.ext.fn "v" [x] ^ 2)⁻¹ by field_simp,
      show 1 + I.ext.fn "v" [x] ^ 2 = I.ext.fn "v" [x] ^ 2 + 1 by ring]
    field_simp
  have dB := (lc.ln _ hB).comp x m2
  have nB := lc.ln_ne _ hB
  have k3 := k1.1
  have k4 := k1.2
  have m3 := m1.1
  have m4 := m1.2
  refine ⟨by tauto, by tauto, by ring, _, dA.mul dB, ?_⟩
  try simp only [Function.comp_apply]
  ring

/-- The conditions of `rule79_differentiable` are exact: if `rule79` holds, so do the conditions. -/
theorem rule79_differentiable_necessary (K : PowerCalc I P) (lc : LogCalc I) (ac : ArctanCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" rule79.conditions rule79.body rule79.result rule79.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rule79.conditions, CondF I P env c)
    (hsome₁ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctan (.pow (.fn "v" (.args
        [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var
        "x")])) (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]))
    (hsome₂ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan
        (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctan (.pow
        (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u"
        (.args [(.var "x")])) (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]) (.args [])) ∧
      CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w"
          (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
          (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))))))]) (.args [])) := by
  have key : ∀ t : 𝕜, (∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] ∧ (I.ext.fnDefined "v" [v] ∧ I.ext.fn
      "v" [v] ≠ 0) ∧ I.arctanDefined (I.ext.fn "v" [v])⁻¹ ∧
      I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v])) →
      DifferentiableAt 𝕜 (fun v => I.ext.fn "v" [v]) t ∧
        DifferentiableAt 𝕜 (fun v => I.ext.fn "w" [v]) t := by
    intro t hN
    obtain ⟨Φ, h1⟩ := shared_defined_three H (by decide) env hc t
      (hN.mono fun v hv => by
        simp [rule79, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
            DefinedF,
          K.pow_neg_one] at hv ⊢
        tauto)
    have h1 := h1.self_of_nhds
    simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
      DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom] at h1
    tauto
  refine ⟨⟨trivial, hsome₁, (dd _).2 fun t hN => ?_⟩, trivial, hsome₂, (dd _).2 fun t hN => ?_⟩
  all_goals
    simp [-eventually_and, eval, evalArgs, Defined, DefinedArgs, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)] at hN ⊢
    obtain ⟨hv1, hw1⟩ := key t (hN.mono fun v hv => by tauto)
    have hv := hN.self_of_nhds
  · have hf : I.arctanDefined (I.ext.fn "v" [t])⁻¹ := by tauto
    exact (ac.arctan _ hf).differentiableAt.comp t (hv1.fun_inv (by tauto))
  · have hf : I.lnDefined (I.ext.fn "w" [t]) := by tauto
    exact (lc.ln _ hf).differentiableAt.comp t hw1

theorem rule79_differentiable_v2fractional_real : CRule.HoldsFX rule79_differentiable.heads
    rule79_differentiable .real :=
  ⟨by simp [Supported, rule79_differentiable.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rule79_differentiable_by_parts (.realWith E) (LogCalc.realWith E) (ArctanCalc.realWith E)
        (.arctanReal E) (.lnReal E)
      (readsDerivative_real (by simp [rule79_differentiable.heads]) hE)
      (readsDifferentiable_real (by simp [rule79_differentiable.heads]) hE)⟩

/-- `listRule78` where the two inner functions are differentiable. -/
def listRule78_differentiable : CRule := {listRule78 with
  id := listRule78.id ++ "_differentiable"
  conditions := listRule78.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctan (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u"
      (.args [(.var "x")])) (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]) (.args []), .pred
      ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args [(.var
      "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan (.fn
      "v" (.args [(.var "x")]))))))]) (.args [])]}

noncomputable def listRule78_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem listRule78_differentiable_by_parts (L : Laws I P) (lc : LogCalc I) (ac : ArctanCalc I) (ha
    : Invertible I.arctan I.arctanDefined)
    (hb : Invertible I.ln I.lnDefined) (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" listRule78_differentiable.conditions
        listRule78_differentiable.body listRule78_differentiable.result
        listRule78_differentiable.integrals := by
  refine L.shared_three (V := .app2 .mul (.app1 .arctan (.fn "v" (.args [(.var "x")]))) (.app1 .ln
      (.fn "w" (.args [(.var "x")])))) (c₂ := -1) (c₃ := -1) (by decide)
    (fun ρ => by simp [val, Dom]) (fun ρ => by simp [val, Dom]) fun env hc x hN y => ?_
  simp only [listRule78_differentiable, listRule78, List.cons_append, List.nil_append, Conds,
      CondVal,
      CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hN ⊢
  have hN1 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "v" [v] ∧ I.arctanDefined (I.ext.fn "v" [v]) :=
    hN.mono fun v hv => by tauto
  have hN2 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2, -⟩ := rd.inner ha hN1 (((dd _).1 hc.1.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  obtain ⟨m1, m2, -⟩ := rd.inner hb hN2 (((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hx := hN.self_of_nhds
  have hA : I.arctanDefined (I.ext.fn "v" [x]) := by tauto
  have hB : I.lnDefined (I.ext.fn "w" [x]) := by tauto
  have dA := (ac.arctan _ hA).comp x k2
  have nA := ac.ne _ hA
  have dB := (lc.ln _ hB).comp x m2
  have nB := lc.ln_ne _ hB
  have k3 := k1.1
  have k4 := k1.2
  have m3 := m1.1
  have m4 := m1.2
  refine ⟨by tauto, by tauto, by ring, _, dA.mul dB, ?_⟩
  try simp only [Function.comp_apply]
  ring

/-- The conditions of `listRule78_differentiable` are exact: if `listRule78` holds, so do the
    conditions. -/
theorem listRule78_differentiable_necessary (K : PowerCalc I P) (lc : LogCalc I) (ac : ArctanCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" listRule78.conditions listRule78.body listRule78.result
        listRule78.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ listRule78.conditions, CondF I P env c)
    (hsome₁ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctan (.fn "v" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn
        "w" (.args [(.var "x")]))))))]))
    (hsome₂ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan
        (.fn "v" (.args [(.var "x")]))))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctan (.fn
        "v" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
        (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]) (.args [])) ∧
      CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w"
          (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
          (.app1 .arctan (.fn "v" (.args [(.var "x")]))))))]) (.args [])) := by
  have key : ∀ t : 𝕜, (∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] ∧ I.ext.fnDefined "v" [v] ∧
      I.arctanDefined (I.ext.fn "v" [v]) ∧
      I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v])) →
      DifferentiableAt 𝕜 (fun v => I.ext.fn "v" [v]) t ∧
        DifferentiableAt 𝕜 (fun v => I.ext.fn "w" [v]) t := by
    intro t hN
    obtain ⟨Φ, h1⟩ := shared_defined_three H (by decide) env hc t
      (hN.mono fun v hv => by
        simp [listRule78, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
            DefinedF,
          K.pow_neg_one] at hv ⊢
        tauto)
    have h1 := h1.self_of_nhds
    simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
      DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom] at h1
    tauto
  refine ⟨⟨trivial, hsome₁, (dd _).2 fun t hN => ?_⟩, trivial, hsome₂, (dd _).2 fun t hN => ?_⟩
  all_goals
    simp [-eventually_and, eval, evalArgs, Defined, DefinedArgs] at hN ⊢
    obtain ⟨hv1, hw1⟩ := key t (hN.mono fun v hv => by tauto)
    have hv := hN.self_of_nhds
  · have hf : I.arctanDefined (I.ext.fn "v" [t]) := by tauto
    exact (ac.arctan _ hf).differentiableAt.comp t hv1
  · have hf : I.lnDefined (I.ext.fn "w" [t]) := by tauto
    exact (lc.ln _ hf).differentiableAt.comp t hw1

theorem listRule78_differentiable_v2fractional_real : CRule.HoldsFX
    listRule78_differentiable.heads listRule78_differentiable .real :=
  ⟨by simp [Supported, listRule78_differentiable.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    listRule78_differentiable_by_parts (.realWith E) (LogCalc.realWith E) (ArctanCalc.realWith E)
        (.arctanReal E) (.lnReal E)
      (readsDerivative_real (by simp [listRule78_differentiable.heads]) hE)
      (readsDifferentiable_real (by simp [listRule78_differentiable.heads]) hE)⟩

/-- `listRule79` where the two inner functions are differentiable. -/
def listRule79_differentiable : CRule := {listRule79 with
  id := listRule79.id ++ "_differentiable"
  conditions := listRule79.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0)
      (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn "w" (.args [(.var "x")]))))))])
      (.args []), .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w"
      (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
      (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))))))]) (.args [])]}

noncomputable def listRule79_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem listRule79_differentiable_by_parts (L : Laws I P) (lc : LogCalc I) (ac : ArctanCalc I) (ha
    : Invertible I.arctan I.arctanDefined)
    (hb : Invertible I.ln I.lnDefined) (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" listRule79_differentiable.conditions
        listRule79_differentiable.body listRule79_differentiable.result
        listRule79_differentiable.integrals := by
  refine L.shared_three (V := .app2 .mul (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int
      (-1)))) (.app1 .ln (.fn "w" (.args [(.var "x")])))) (c₂ := 1) (c₃ := -1) (by decide)
    (fun ρ => by simp [val, Dom]) (fun ρ => by simp [val, Dom]) fun env hc x hN y => ?_
  simp only [listRule79_differentiable, listRule79, List.cons_append, List.nil_append, Conds,
      CondVal,
      CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hN ⊢
  have e0 : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  simp only [e0, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_one] at hc
  have hN1 : ∀ᶠ v in 𝓝 x, (I.ext.fnDefined "v" [v] ∧ I.ext.fn "v" [v] ≠ 0) ∧ I.arctanDefined
      (I.ext.fn "v" [v])⁻¹ :=
    hN.mono fun v hv => by tauto
  have hN2 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2, -⟩ := rd.inner_inv ha hN1 (((dd _).1 hc.1.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  obtain ⟨m1, m2, -⟩ := rd.inner hb hN2 (((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hx := hN.self_of_nhds
  have hA : I.arctanDefined (I.ext.fn "v" [x])⁻¹ := by tauto
  have hB : I.lnDefined (I.ext.fn "w" [x]) := by tauto
  have h0 : I.ext.fn "v" [x] ≠ 0 := by tauto
  have nA : 1 + I.ext.fn "v" [x] ^ 2 ≠ 0 := by
    intro h
    refine ac.ne _ hA ?_
    field_simp
    linear_combination h
  have dA : HasDerivAt (fun v => I.arctan (I.ext.fn "v" [v])⁻¹)
      (-(1 + I.ext.fn "v" [x] ^ 2)⁻¹ * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v"
          [v]] [x]) x := by
    refine ((ac.arctan _ hA).comp x (k2.fun_inv h0)).congr_deriv ?_
    have h1 : I.ext.fn "v" [x] ^ 2 + 1 ≠ 0 := fun h => nA (by linear_combination h)
    rw [show 1 + (I.ext.fn "v" [x])⁻¹ ^ 2 =
      (I.ext.fn "v" [x] ^ 2 + 1) * (I.ext.fn "v" [x] ^ 2)⁻¹ by field_simp,
      show 1 + I.ext.fn "v" [x] ^ 2 = I.ext.fn "v" [x] ^ 2 + 1 by ring]
    field_simp
  have dB := (lc.ln _ hB).comp x m2
  have nB := lc.ln_ne _ hB
  have k3 := k1.1
  have k4 := k1.2
  have m3 := m1.1
  have m4 := m1.2
  refine ⟨by tauto, by tauto, by ring, _, dA.mul dB, ?_⟩
  try simp only [Function.comp_apply]
  ring

/-- The conditions of `listRule79_differentiable` are exact: if `listRule79` holds, so do the
    conditions. -/
theorem listRule79_differentiable_necessary (K : PowerCalc I P) (lc : LogCalc I) (ac : ArctanCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" listRule79.conditions listRule79.body listRule79.result
        listRule79.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ listRule79.conditions, CondF I P env c)
    (hsome₁ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .arctan (.pow (.fn "v" (.args
        [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var
        "x")])) (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]))
    (hsome₂ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan
        (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctan (.pow
        (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u"
        (.args [(.var "x")])) (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]) (.args [])) ∧
      CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w"
          (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
          (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))))))]) (.args [])) := by
  have key : ∀ t : 𝕜, (∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] ∧ (I.ext.fnDefined "v" [v] ∧ I.ext.fn
      "v" [v] ≠ 0) ∧ I.arctanDefined (I.ext.fn "v" [v])⁻¹ ∧
      I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v])) →
      DifferentiableAt 𝕜 (fun v => I.ext.fn "v" [v]) t ∧
        DifferentiableAt 𝕜 (fun v => I.ext.fn "w" [v]) t := by
    intro t hN
    obtain ⟨Φ, h1⟩ := shared_defined_three H (by decide) env hc t
      (hN.mono fun v hv => by
        simp [listRule79, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
            DefinedF,
          K.pow_neg_one] at hv ⊢
        tauto)
    have h1 := h1.self_of_nhds
    simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
      DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom] at h1
    tauto
  refine ⟨⟨trivial, hsome₁, (dd _).2 fun t hN => ?_⟩, trivial, hsome₂, (dd _).2 fun t hN => ?_⟩
  all_goals
    simp [-eventually_and, eval, evalArgs, Defined, DefinedArgs, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)] at hN ⊢
    obtain ⟨hv1, hw1⟩ := key t (hN.mono fun v hv => by tauto)
    have hv := hN.self_of_nhds
  · have hf : I.arctanDefined (I.ext.fn "v" [t])⁻¹ := by tauto
    exact (ac.arctan _ hf).differentiableAt.comp t (hv1.fun_inv (by tauto))
  · have hf : I.lnDefined (I.ext.fn "w" [t]) := by tauto
    exact (lc.ln _ hf).differentiableAt.comp t hw1

theorem listRule79_differentiable_v2fractional_real : CRule.HoldsFX
    listRule79_differentiable.heads listRule79_differentiable .real :=
  ⟨by simp [Supported, listRule79_differentiable.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    listRule79_differentiable_by_parts (.realWith E) (LogCalc.realWith E) (ArctanCalc.realWith E)
        (.arctanReal E) (.lnReal E)
      (readsDerivative_real (by simp [listRule79_differentiable.heads]) hE)
      (readsDifferentiable_real (by simp [listRule79_differentiable.heads]) hE)⟩

end

end OSR.Rubi.S5_3_7
