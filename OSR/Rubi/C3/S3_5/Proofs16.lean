-- NOT CHECKED BY LEAN YET (rule35_differentiable, rule40_differentiable, listRule43_differentiable)
module

public import OSR.HeadSemantics
public import OSR.Rubi.C3.S3_5.Stated2
public import OSR.Rubi.C3.S3_5.Stated5
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.ThreeIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: proofs by parts with an arbitrary inner function (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule35` where the inner function is differentiable. -/
def rule35_differentiable : CRule := {rule35 with
  id := rule35.id ++ "_differentiable"
  conditions := rule35.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .ln (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.int 1) (.pow
      (.app2 .add (.app2 .add (.var "Qx0") (.app2 .mul (.var "Qx1") (.var "x"))) (.app2 .mul (.var
      "Qx2") (.pow (.var "x") (.int 2)))) (.int (-1))))))]) (.args [])]}

noncomputable def rule35_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule35_differentiable_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I)
    (hi : Invertible I.ln I.lnDefined)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" rule35_differentiable.conditions rule35_differentiable.body
        rule35_differentiable.result rule35_differentiable.integrals := by
  refine L.shared_reduction (V := (.app1 .ln (.fn "u" (.args [(.var "x")]))))
    (V' := derivative% {rule35 with
      result := (.app1 .ln (.fn "u" (.args [(.var "x")])))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.var "I2")))
    (T' := derivative% {rule35 with
      result := (.app2 .mul (.int (-1)) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inr rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rule35_differentiable, rule35, List.cons_append, List.nil_append, Conds, CondVal,
      CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ I.lnDefined (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.inner hi hN' ((((dd _).1 hc.2.2.2 x (hN.mono fun v hv => by
    have e2 : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq (2 : 𝕜) 2).2 (by simp)
    have e1 : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)
    have p2 : ∀ u : 𝕜, P.pow u 2 = u ^ 2 := L.pow.pow_two
    simp [e1, e2]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : I.lnDefined (I.ext.fn "u" [x]) := by tauto
  have h0 := lc.ln_ne _ hf
  obtain ⟨s, o⟩ := FnDeriv.ln lc hf rfl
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

/-- The condition of `rule35_differentiable` is exact: if `rule35` holds, so does the condition. -/
theorem rule35_differentiable_necessary (K : PowerCalc I P) (lc : LogCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rule35.conditions, CondF I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var
        "Qx0") (.app2 .mul (.var "Qx1") (.var "x"))) (.app2 .mul (.var "Qx2") (.pow (.var "x")
        (.int 2)))) (.int (-1))))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "u"
        (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.int 1) (.pow (.app2 .add (.app2
        .add (.var "Qx0") (.app2 .mul (.var "Qx1") (.var "x"))) (.app2 .mul (.var "Qx2") (.pow
        (.var "x") (.int 2)))) (.int (-1))))))]) (.args [])) := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := shared_defined H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rule35, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
        K.pow_neg_one, K.pow_two, (I.toInt?_eq (2 : 𝕜) 2).2 (by simp),
        (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom, (I.toInt?_eq (2 : 𝕜) 2).2 (by simp),
    (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : I.lnDefined (I.ext.fn "u" [t]) := by tauto
  exact (lc.ln _ hf).differentiableAt.comp t hu

theorem rule35_differentiable_v2fractional_real : CRule.HoldsFX rule35_differentiable.heads
    rule35_differentiable .real :=
  ⟨by simp [Supported, rule35_differentiable.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rule35_differentiable_by_parts (.realWith E) (LogCalc.realWith E)  (.lnReal E)
      (readsDerivative_real (by simp [rule35_differentiable.heads]) hE)
      (readsDifferentiable_real (by simp [rule35_differentiable.heads]) hE)⟩

/-- `rule37` where the inner function is differentiable. -/
def rule37_differentiable : CRule := {rule37 with
  id := rule37.id ++ "_differentiable"
  conditions := rule37.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .ln (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def rule37_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule37_differentiable_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I)
    (hi : Invertible I.ln I.lnDefined)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" rule37_differentiable.conditions rule37_differentiable.body
        rule37_differentiable.result rule37_differentiable.integrals := by
  refine L.shared_reduction (V := (.app1 .ln (.fn "u" (.args [(.var "x")]))))
    (V' := derivative% {rule37 with
      result := (.app1 .ln (.fn "u" (.args [(.var "x")])))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.var "I2")))
    (T' := derivative% {rule37 with
      result := (.app2 .mul (.int (-1)) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rule37_differentiable, rule37, List.cons_append, List.nil_append, Conds, CondVal,
      CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ I.lnDefined (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.inner hi hN' ((((dd _).1 hc.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : I.lnDefined (I.ext.fn "u" [x]) := by tauto
  have h0 := lc.ln_ne _ hf
  obtain ⟨s, o⟩ := FnDeriv.ln lc hf rfl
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

/-- The condition of `rule37_differentiable` is exact: if `rule37` holds, so does the condition. -/
theorem rule37_differentiable_necessary (K : PowerCalc I P) (lc : LogCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rule37.conditions, CondF I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "u"
        (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args []))
        := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := shared_defined H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [rule37, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF, DefinedF,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : I.lnDefined (I.ext.fn "u" [t]) := by tauto
  exact (lc.ln _ hf).differentiableAt.comp t hu

theorem rule37_differentiable_v2fractional_real : CRule.HoldsFX rule37_differentiable.heads
    rule37_differentiable .real :=
  ⟨by simp [Supported, rule37_differentiable.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rule37_differentiable_by_parts (.realWith E) (LogCalc.realWith E)  (.lnReal E)
      (readsDerivative_real (by simp [rule37_differentiable.heads]) hE)
      (readsDifferentiable_real (by simp [rule37_differentiable.heads]) hE)⟩

/-- `listRule41` where the inner function is differentiable. -/
def listRule41_differentiable : CRule := {listRule41 with
  id := listRule41.id ++ "_differentiable"
  conditions := listRule41.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .ln (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var
      "x")]))))]) (.args [])]}

noncomputable def listRule41_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem listRule41_differentiable_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I)
    (hi : Invertible I.ln I.lnDefined)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" listRule41_differentiable.conditions
        listRule41_differentiable.body listRule41_differentiable.result
        listRule41_differentiable.integrals := by
  refine L.shared_reduction (V := (.app1 .ln (.fn "u" (.args [(.var "x")]))))
    (V' := derivative% {listRule41 with
      result := (.app1 .ln (.fn "u" (.args [(.var "x")])))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.var "I2")))
    (T' := derivative% {listRule41 with
      result := (.app2 .mul (.int (-1)) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [listRule41_differentiable, listRule41, List.cons_append, List.nil_append, Conds,
      CondVal, CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ I.lnDefined (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.inner hi hN' ((((dd _).1 hc.2 x (hN.mono fun v hv => by
    try simp only [Int.cast_zero, zero_mul, add_zero]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : I.lnDefined (I.ext.fn "u" [x]) := by tauto
  have h0 := lc.ln_ne _ hf
  obtain ⟨s, o⟩ := FnDeriv.ln lc hf rfl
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

/-- The condition of `listRule41_differentiable` is exact: if `listRule41` holds, so does the
    condition. -/
theorem listRule41_differentiable_necessary (K : PowerCalc I P) (lc : LogCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" listRule41.conditions listRule41.body listRule41.result
        listRule41.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ listRule41.conditions, CondF I P env c)
    (hsome : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "u" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "u"
        (.args [(.var "x")]))) (.app2 .mul (.int 0) (.fn "v" (.args [(.var "x")]))))]) (.args []))
        := by
  refine ⟨trivial, hsome, (dd _).2 fun t hN => ?_⟩
  obtain ⟨Φ, h1⟩ := shared_defined H (by decide) (by decide) env hc t
    (hN.mono fun v hv => by
      simp [listRule41, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
          DefinedF,
        K.pow_neg_one] at hv ⊢
      tauto)
  have h1 := h1.self_of_nhds
  have hv := hN.self_of_nhds
  simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom]
    at h1 hv ⊢
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := by tauto
  have hf : I.lnDefined (I.ext.fn "u" [t]) := by tauto
  exact (lc.ln _ hf).differentiableAt.comp t hu

theorem listRule41_differentiable_v2fractional_real : CRule.HoldsFX
    listRule41_differentiable.heads listRule41_differentiable .real :=
  ⟨by simp [Supported, listRule41_differentiable.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    listRule41_differentiable_by_parts (.realWith E) (LogCalc.realWith E)  (.lnReal E)
      (readsDerivative_real (by simp [listRule41_differentiable.heads]) hE)
      (readsDifferentiable_real (by simp [listRule41_differentiable.heads]) hE)⟩

theorem rule38_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals := by
  refine L.shared_reduction (V := (.app1 .ln (.fn "u" (.args [(.var "x")]))))
    (V' := derivative% {rule38 with
      result := (.app1 .ln (.fn "u" (.args [(.var "x")])))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.var "I2")))
    (T' := derivative% {rule38 with
      result := (.app2 .mul (.int (-1)) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rule38, List.cons_append, List.nil_append, Conds, CondVal, CondF, Dom, val,
      Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hF hN hz ⊢
  obtain ⟨k1, k2⟩ := rd.at (hN.mono fun v hv => by tauto) ((dd _).1 hc.2 x
    (hN.mono fun v hv => by tauto))
  have k7 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] := hN.mono fun v hv => by tauto
  have hf : I.lnDefined (I.ext.fn "u" [x]) := by tauto
  have h0 := lc.ln_ne _ hf
  obtain ⟨s, o⟩ := FnDeriv.ln lc hf rfl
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

theorem rule38_v2fractional_real : CRule.HoldsFX rule38.heads rule38 .real :=
  ⟨by simp [Supported, rule38.heads, Heads.derivative, Heads.differentiable], fun E hE =>
    rule38_by_parts (.realWith E) (LogCalc.realWith E)  
      (readsDerivative_real (by simp [rule38.heads]) hE)
      (readsDifferentiable_real (by simp [rule38.heads]) hE)⟩

theorem listRule42_by_parts [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" listRule42.conditions listRule42.body listRule42.result
        listRule42.integrals := by
  refine L.shared_reduction (V := (.app1 .ln (.fn "u" (.args [(.var "x")]))))
    (V' := derivative% {listRule42 with
      result := (.app1 .ln (.fn "u" (.args [(.var "x")])))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.var "I2")))
    (T' := derivative% {listRule42 with
      result := (.app2 .mul (.int (-1)) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [listRule42, List.cons_append, List.nil_append, Conds, CondVal, CondF, Dom, val,
      Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, Smooth, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hF hN hz ⊢
  obtain ⟨k1, k2⟩ := rd.at (hN.mono fun v hv => by tauto) ((dd _).1 hc.2 x
    (hN.mono fun v hv => by tauto))
  have k7 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] := hN.mono fun v hv => by tauto
  have hf : I.lnDefined (I.ext.fn "u" [x]) := by tauto
  have h0 := lc.ln_ne _ hf
  obtain ⟨s, o⟩ := FnDeriv.ln lc hf rfl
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

theorem listRule42_v2fractional_real : CRule.HoldsFX listRule42.heads listRule42 .real :=
  ⟨by simp [Supported, listRule42.heads, Heads.derivative, Heads.differentiable], fun E hE =>
    listRule42_by_parts (.realWith E) (LogCalc.realWith E)  
      (readsDerivative_real (by simp [listRule42.heads]) hE)
      (readsDifferentiable_real (by simp [listRule42.heads]) hE)⟩

/-- `rule40` where the two inner functions are differentiable. -/
def rule40_differentiable : CRule := {rule40 with
  id := rule40.id ++ "_differentiable"
  conditions := rule40.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .ln (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args
      [(.var "x")])) (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]) (.args []), .pred ⟨"osr1",
      "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args [(.var "x")]))) (.app2
      .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn "v" (.args [(.var
      "x")]))))))]) (.args [])]}

noncomputable def rule40_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule40_differentiable_by_parts (L : Laws I P) (lc : LogCalc I) (ha : Invertible I.ln
    I.lnDefined)
    (hb : Invertible I.ln I.lnDefined) (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" rule40_differentiable.conditions rule40_differentiable.body
        rule40_differentiable.result rule40_differentiable.integrals := by
  refine L.shared_three (V := .app2 .mul (.app1 .ln (.fn "v" (.args [(.var "x")]))) (.app1 .ln
      (.fn "w" (.args [(.var "x")])))) (c₂ := -1) (c₃ := -1) (by decide)
    (fun ρ => by simp [val, Dom]) (fun ρ => by simp [val, Dom]) fun env hc x hN y => ?_
  simp only [rule40_differentiable, rule40, List.cons_append, List.nil_append, Conds, CondVal,
      CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hN ⊢
  have hN1 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "v" [v] ∧ I.lnDefined (I.ext.fn "v" [v]) :=
    hN.mono fun v hv => by tauto
  have hN2 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2, -⟩ := rd.inner ha hN1 (((dd _).1 hc.1.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  obtain ⟨m1, m2, -⟩ := rd.inner hb hN2 (((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hx := hN.self_of_nhds
  have hA : I.lnDefined (I.ext.fn "v" [x]) := by tauto
  have hB : I.lnDefined (I.ext.fn "w" [x]) := by tauto
  have dA := (lc.ln _ hA).comp x k2
  have nA := lc.ln_ne _ hA
  have dB := (lc.ln _ hB).comp x m2
  have nB := lc.ln_ne _ hB
  have k3 := k1.1
  have k4 := k1.2
  have m3 := m1.1
  have m4 := m1.2
  refine ⟨by tauto, by tauto, by ring, _, dA.mul dB, ?_⟩
  simp only [Function.comp_apply]
  ring

/-- The conditions of `rule40_differentiable` are exact: if `rule40` holds, so do the conditions. -/
theorem rule40_differentiable_necessary (K : PowerCalc I P) (lc : LogCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" rule40.conditions rule40.body rule40.result rule40.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rule40.conditions, CondF I P env c)
    (hsome₁ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "v" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn
        "w" (.args [(.var "x")]))))))]))
    (hsome₂ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn
        "v" (.args [(.var "x")]))))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "v"
        (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
        (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]) (.args [])) ∧
      CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w"
          (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
          (.app1 .ln (.fn "v" (.args [(.var "x")]))))))]) (.args [])) := by
  have key : ∀ t : 𝕜, (∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] ∧ I.ext.fnDefined "v" [v] ∧
      I.lnDefined (I.ext.fn "v" [v]) ∧
      I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v])) →
      DifferentiableAt 𝕜 (fun v => I.ext.fn "v" [v]) t ∧
        DifferentiableAt 𝕜 (fun v => I.ext.fn "w" [v]) t := by
    intro t hN
    obtain ⟨Φ, h1⟩ := shared_defined H (by decide) (by decide) env hc t
      (hN.mono fun v hv => by
        simp [rule40, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
            DefinedF,
          K.pow_neg_one] at hv ⊢
        tauto)
    have h1 := h1.self_of_nhds
    simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
      DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom] at h1
    tauto
  refine ⟨⟨trivial, hsome₁, (dd _).2 fun t hN => ?_⟩, trivial, hsome₂, (dd _).2 fun t hN => ?_⟩
  all_goals
    simp [eval, evalArgs, Defined, DefinedArgs] at hN ⊢
    obtain ⟨hv1, hw1⟩ := key t (hN.mono fun v hv => by tauto)
    have hv := hN.self_of_nhds
  · have hf : I.lnDefined (I.ext.fn "v" [t]) := by tauto
    exact (lc.ln _ hf).differentiableAt.comp t hv1
  · have hf : I.lnDefined (I.ext.fn "w" [t]) := by tauto
    exact (lc.ln _ hf).differentiableAt.comp t hw1

theorem rule40_differentiable_v2fractional_real : CRule.HoldsFX rule40_differentiable.heads
    rule40_differentiable .real :=
  ⟨by simp [Supported, rule40_differentiable.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rule40_differentiable_by_parts (.realWith E) (LogCalc.realWith E) (.lnReal E) (.lnReal E)
      (readsDerivative_real (by simp [rule40_differentiable.heads]) hE)
      (readsDifferentiable_real (by simp [rule40_differentiable.heads]) hE)⟩

/-- `listRule43` where the two inner functions are differentiable. -/
def listRule43_differentiable : CRule := {listRule43 with
  id := listRule43.id ++ "_differentiable"
  conditions := listRule43.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .ln (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args
      [(.var "x")])) (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]) (.args []), .pred ⟨"osr1",
      "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args [(.var "x")]))) (.app2
      .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn "v" (.args [(.var
      "x")]))))))]) (.args [])]}

noncomputable def listRule43_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem listRule43_differentiable_by_parts (L : Laws I P) (lc : LogCalc I) (ha : Invertible I.ln
    I.lnDefined)
    (hb : Invertible I.ln I.lnDefined) (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" listRule43_differentiable.conditions
        listRule43_differentiable.body listRule43_differentiable.result
        listRule43_differentiable.integrals := by
  refine L.shared_three (V := .app2 .mul (.app1 .ln (.fn "v" (.args [(.var "x")]))) (.app1 .ln
      (.fn "w" (.args [(.var "x")])))) (c₂ := -1) (c₃ := -1) (by decide)
    (fun ρ => by simp [val, Dom]) (fun ρ => by simp [val, Dom]) fun env hc x hN y => ?_
  simp only [listRule43_differentiable, listRule43, List.cons_append, List.nil_append, Conds,
      CondVal,
      CondF, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, evalF,
    evalArgsF, DefinedF, DefinedArgsF, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hc hN ⊢
  have hN1 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "v" [v] ∧ I.lnDefined (I.ext.fn "v" [v]) :=
    hN.mono fun v hv => by tauto
  have hN2 : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2, -⟩ := rd.inner ha hN1 (((dd _).1 hc.1.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  obtain ⟨m1, m2, -⟩ := rd.inner hb hN2 (((dd _).1 hc.2.2 x (hN.mono fun v hv => by
    tauto)).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hx := hN.self_of_nhds
  have hA : I.lnDefined (I.ext.fn "v" [x]) := by tauto
  have hB : I.lnDefined (I.ext.fn "w" [x]) := by tauto
  have dA := (lc.ln _ hA).comp x k2
  have nA := lc.ln_ne _ hA
  have dB := (lc.ln _ hB).comp x m2
  have nB := lc.ln_ne _ hB
  have k3 := k1.1
  have k4 := k1.2
  have m3 := m1.1
  have m4 := m1.2
  refine ⟨by tauto, by tauto, by ring, _, dA.mul dB, ?_⟩
  simp only [Function.comp_apply]
  ring

/-- The conditions of `listRule43_differentiable` are exact: if `listRule43` holds, so do the
    conditions. -/
theorem listRule43_differentiable_necessary (K : PowerCalc I P) (lc : LogCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I)
    (H : AntiderivSharedHoldsF I P "x" listRule43.conditions listRule43.body listRule43.result
        listRule43.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ listRule43.conditions, CondF I P env c)
    (hsome₁ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "v" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn
        "w" (.args [(.var "x")]))))))]))
    (hsome₂ : DefinedSomewhere I env "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args [(.var
        "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn
        "v" (.args [(.var "x")]))))))])) :
    CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "v"
        (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
        (.app1 .ln (.fn "w" (.args [(.var "x")]))))))]) (.args [])) ∧
      CondF I P env (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w"
          (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")]))
          (.app1 .ln (.fn "v" (.args [(.var "x")]))))))]) (.args [])) := by
  have key : ∀ t : 𝕜, (∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] ∧ I.ext.fnDefined "v" [v] ∧
      I.lnDefined (I.ext.fn "v" [v]) ∧
      I.ext.fnDefined "w" [v] ∧ I.lnDefined (I.ext.fn "w" [v])) →
      DifferentiableAt 𝕜 (fun v => I.ext.fn "v" [v]) t ∧
        DifferentiableAt 𝕜 (fun v => I.ext.fn "w" [v]) t := by
    intro t hN
    obtain ⟨Φ, h1⟩ := shared_defined H (by decide) (by decide) env hc t
      (hN.mono fun v hv => by
        simp [listRule43, evalF, evalArgsF, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
            DefinedF,
          K.pow_neg_one] at hv ⊢
        tauto)
    have h1 := h1.self_of_nhds
    simp [recEnv, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
      DefinedArgsF, DefinedF, DefinedSomewhere, rd.dom] at h1
    tauto
  refine ⟨⟨trivial, hsome₁, (dd _).2 fun t hN => ?_⟩, trivial, hsome₂, (dd _).2 fun t hN => ?_⟩
  all_goals
    simp [eval, evalArgs, Defined, DefinedArgs] at hN ⊢
    obtain ⟨hv1, hw1⟩ := key t (hN.mono fun v hv => by tauto)
    have hv := hN.self_of_nhds
  · have hf : I.lnDefined (I.ext.fn "v" [t]) := by tauto
    exact (lc.ln _ hf).differentiableAt.comp t hv1
  · have hf : I.lnDefined (I.ext.fn "w" [t]) := by tauto
    exact (lc.ln _ hf).differentiableAt.comp t hw1

theorem listRule43_differentiable_v2fractional_real : CRule.HoldsFX
    listRule43_differentiable.heads listRule43_differentiable .real :=
  ⟨by simp [Supported, listRule43_differentiable.heads, Heads.derivative, Heads.differentiable],
      fun E hE =>
    listRule43_differentiable_by_parts (.realWith E) (LogCalc.realWith E) (.lnReal E) (.lnReal E)
      (readsDerivative_real (by simp [listRule43_differentiable.heads]) hE)
      (readsDifferentiable_real (by simp [listRule43_differentiable.heads]) hE)⟩

end

end OSR.Rubi.S3_5
