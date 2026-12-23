module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C5.S5_3_7.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_3_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule69` where the inner function is differentiable. -/
def rule69_differentiable : CRule := {rule69 with
  id := rule69.id ++ "_differentiable"
  conditions := rule69.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arctan
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rule69_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule69_differentiable_reduction [CharZero 𝕜] (L : Laws I P) (ac : ArctanCalc I)
    (hi : Invertible I.arctan I.arctanDefined)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule69_differentiable.conditions rule69_differentiable.body
        rule69_differentiable.result rule69_differentiable.integrals := by
  refine L.reduction_near (derivative% rule69_differentiable) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rule69_differentiable, rule69, List.cons_append, List.nil_append, Conds, CondVal,
      CondF, Doms, Dom, val, withHoles,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, Smooth,
    evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
        DefinedF,
    DefinedSomewhere, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  obtain ⟨hu, hf⟩ := hF
  obtain ⟨k1, k2⟩ := rd.inner hi hN ((dd _).1 hc.2 x hN)
  have h0 := ac.ne _ hf
  refine ⟨⟨k1, ⟨hu, h0⟩⟩, ⟨⟨hu, hf⟩, k2, FnDeriv.arctan ac hf rfl⟩, ?_⟩
  ring

theorem rule69_differentiable_v2fractional_real : CRule.HoldsFX rule69_differentiable.heads
    rule69_differentiable .real :=
  ⟨by simp [Supported, rule69_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule69_differentiable_reduction (.realWith E) (ArctanCalc.realWith E)
        (.arctanReal E)
      (readsDerivative_real (by simp [rule69_differentiable.heads]) hE) (readsDifferentiable_real
          (by simp [rule69_differentiable.heads]) hE)⟩

/-- `rule70` where the inner function is differentiable. -/
def rule70_differentiable : CRule := {rule70 with
  id := rule70.id ++ "_differentiable"
  conditions := rule70.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arctan
      (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))]) (.args [])]}

noncomputable def rule70_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule70_differentiable_reduction [CharZero 𝕜] (L : Laws I P) (ac : ArctanCalc I)
    (hi : Invertible I.arctan I.arctanDefined)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule70_differentiable.conditions rule70_differentiable.body
        rule70_differentiable.result rule70_differentiable.integrals := by
  refine L.reduction_near (derivative% rule70_differentiable) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rule70_differentiable, rule70, List.cons_append, List.nil_append, Conds, CondVal,
      CondF, Doms, Dom, val, withHoles,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, Smooth,
    evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
        DefinedF,
    DefinedSomewhere, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  have e0 : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  simp only [e0, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const,
      zpow_neg, zpow_one] at hc
  have hF' := hF
  have hf := hF.2
  have hu := hF.1.1
  obtain ⟨k1, k2⟩ := rd.inner_inv hi hN ((dd _).1 hc.2 x hN)
  have hu0 : I.ext.fn "u" [x] ≠ 0 := hF'.1.2
  have hw : 1 + (I.ext.fn "u" [x])⁻¹ ^ 2 ≠ 0 := ac.ne _ hf
  have h0 : 1 + I.ext.fn "u" [x] ^ 2 ≠ 0 := by
    intro h
    refine hw ?_
    field_simp
    linear_combination h
  have e1 : (1 + (I.ext.fn "u" [x])⁻¹ ^ 2)⁻¹ * (-1 * (I.ext.fn "u" [x] ^ 2)⁻¹) = -1 *
      (1 + I.ext.fn "u" [x] ^ 2)⁻¹ := by
    have h1 : I.ext.fn "u" [x] ^ 2 + 1 ≠ 0 := fun h => h0 (by linear_combination h)
    rw [show 1 + (I.ext.fn "u" [x])⁻¹ ^ 2 = (I.ext.fn "u" [x] ^ 2 + 1) * (I.ext.fn "u"
        [x] ^ 2)⁻¹ by field_simp,
      show 1 + I.ext.fn "u" [x] ^ 2 = (I.ext.fn "u" [x] ^ 2 + 1) by ring]
    field_simp
  refine ⟨⟨k1, hu, h0⟩, ⟨hF, k2, FnDeriv.arctan ac hf rfl⟩, ?_⟩
  linear_combination x * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [x] * e1

theorem rule70_differentiable_v2fractional_real : CRule.HoldsFX rule70_differentiable.heads
    rule70_differentiable .real :=
  ⟨by simp [Supported, rule70_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule70_differentiable_reduction (.realWith E) (ArctanCalc.realWith E)
        (.arctanReal E)
      (readsDerivative_real (by simp [rule70_differentiable.heads]) hE) (readsDifferentiable_real
          (by simp [rule70_differentiable.heads]) hE)⟩

/-- `rule76` where the inner function is differentiable. -/
def rule76_differentiable : CRule := {rule76 with
  id := rule76.id ++ "_differentiable"
  conditions := rule76.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctan (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app1 .ln (.fn "w"
      (.args [(.var "x")])))))]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args
        [(.var "x")]))) (.app2 .mul (.int 0) (.app1 .arctan (.fn "v" (.args [(.var "x")])))))])
        (.args [])]}

noncomputable def rule76_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule76_differentiable_reduction [CharZero 𝕜] (L : Laws I P) (ac : ArctanCalc I)
    (lc : LogCalc I)
    (hi : Invertible I.arctan I.arctanDefined)
    (hi1 : Invertible I.ln I.lnDefined)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule76_differentiable.conditions rule76_differentiable.body
        rule76_differentiable.result rule76_differentiable.integrals := by
  refine L.reduction_near (derivative% rule76_differentiable) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rule76_differentiable, rule76, List.cons_append, List.nil_append, Conds, CondVal,
      CondF, Doms, Dom, val, withHoles,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, Smooth,
    evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
        DefinedF,
    DefinedSomewhere, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  obtain ⟨⟨-, hc1⟩, -, hc2⟩ := hc
  obtain ⟨k1, k2⟩ := rd.inner hi (hN.mono fun _ h => h.1) ((dd _).1 hc1 x hN)
  obtain ⟨k3, k4⟩ := rd.inner hi1 (hN.mono fun _ h => h.2)
    ((dd _).1 hc2 x (hN.mono fun _ h => ⟨h.2, h.1⟩))
  have hw0 := lc.ln_ne _ hF.2.2
  have hF' := hF.1
  have hf := hF'.2
  have hu := hF'.1
  have h0 := ac.ne _ hf
  refine ⟨⟨⟨⟨hF.2, k1⟩, hu, h0⟩, ⟨hF', k3⟩, hF.2.1, hw0⟩, ⟨hF, ⟨k2, FnDeriv.arctan ac hf rfl⟩, k4,
    FnDeriv.ln lc hF.2.2 rfl⟩, ?_⟩
  ring

theorem rule76_differentiable_v2fractional_real : CRule.HoldsFX rule76_differentiable.heads
    rule76_differentiable .real :=
  ⟨by simp [Supported, rule76_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule76_differentiable_reduction (.realWith E) (ArctanCalc.realWith E)
        (LogCalc.realWith E) (.arctanReal E) (.lnReal E)
      (readsDerivative_real (by simp [rule76_differentiable.heads]) hE) (readsDifferentiable_real
          (by simp [rule76_differentiable.heads]) hE)⟩

/-- `rule77` where the inner function is differentiable. -/
def rule77_differentiable : CRule := {rule77 with
  id := rule77.id ++ "_differentiable"
  conditions := rule77.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0)
      (.app1 .ln (.fn "w" (.args [(.var "x")])))))]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args
        [(.var "x")]))) (.app2 .mul (.int 0) (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")]))
        (.int (-1))))))]) (.args [])]}

noncomputable def rule77_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule77_differentiable_reduction [CharZero 𝕜] (L : Laws I P) (ac : ArctanCalc I)
    (lc : LogCalc I)
    (hi : Invertible I.arctan I.arctanDefined)
    (hi1 : Invertible I.ln I.lnDefined)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule77_differentiable.conditions rule77_differentiable.body
        rule77_differentiable.result rule77_differentiable.integrals := by
  refine L.reduction_near (derivative% rule77_differentiable) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rule77_differentiable, rule77, List.cons_append, List.nil_append, Conds, CondVal,
      CondF, Doms, Dom, val, withHoles,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, Smooth,
    evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
        DefinedF,
    DefinedSomewhere, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  have e0 : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  simp only [e0, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const,
      zpow_neg, zpow_one] at hc
  obtain ⟨⟨-, hc1⟩, -, hc2⟩ := hc
  obtain ⟨k1, k2⟩ := rd.inner_inv hi (hN.mono fun _ h => h.1) ((dd _).1 hc1 x hN)
  obtain ⟨k3, k4⟩ := rd.inner hi1 (hN.mono fun _ h => h.2)
    ((dd _).1 hc2 x (hN.mono fun _ h => ⟨h.2, h.1⟩))
  have hw0 := lc.ln_ne _ hF.2.2
  have hF' := hF.1
  have hf := hF'.2
  have hu := hF'.1.1
  have hu0 : I.ext.fn "v" [x] ≠ 0 := hF'.1.2
  have hw : 1 + (I.ext.fn "v" [x])⁻¹ ^ 2 ≠ 0 := ac.ne _ hf
  have h0 : 1 + I.ext.fn "v" [x] ^ 2 ≠ 0 := by
    intro h
    refine hw ?_
    field_simp
    linear_combination h
  have e1 : (1 + (I.ext.fn "v" [x])⁻¹ ^ 2)⁻¹ * (-1 * (I.ext.fn "v" [x] ^ 2)⁻¹) = -1 *
      (1 + I.ext.fn "v" [x] ^ 2)⁻¹ := by
    have h1 : I.ext.fn "v" [x] ^ 2 + 1 ≠ 0 := fun h => h0 (by linear_combination h)
    rw [show 1 + (I.ext.fn "v" [x])⁻¹ ^ 2 = (I.ext.fn "v" [x] ^ 2 + 1) * (I.ext.fn "v"
        [x] ^ 2)⁻¹ by field_simp,
      show 1 + I.ext.fn "v" [x] ^ 2 = (I.ext.fn "v" [x] ^ 2 + 1) by ring]
    field_simp
  refine ⟨⟨⟨⟨hF.2, k1⟩, hu, h0⟩, ⟨hF', k3⟩, hF.2.1, hw0⟩, ⟨hF, ⟨k2, FnDeriv.arctan ac hf rfl⟩, k4,
    FnDeriv.ln lc hF.2.2 rfl⟩, ?_⟩
  linear_combination x * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [x] * I.ln
      (I.ext.fn "w" [x]) * e1

theorem rule77_differentiable_v2fractional_real : CRule.HoldsFX rule77_differentiable.heads
    rule77_differentiable .real :=
  ⟨by simp [Supported, rule77_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule77_differentiable_reduction (.realWith E) (ArctanCalc.realWith E)
        (LogCalc.realWith E) (.arctanReal E) (.lnReal E)
      (readsDerivative_real (by simp [rule77_differentiable.heads]) hE) (readsDifferentiable_real
          (by simp [rule77_differentiable.heads]) hE)⟩

/-- `rule73` where the inner function is differentiable. -/
def rule73_differentiable : CRule := {rule73 with
  id := rule73.id ++ "_differentiable"
  conditions := rule73.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arctan
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rule73_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule73_differentiable_reduction (K : PowerCalc I P) (ac : ArctanCalc I)
    (hi : Invertible I.arctan I.arctanDefined)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivSharedHoldsF I P "x" rule73_differentiable.conditions rule73_differentiable.body
        rule73_differentiable.result rule73_differentiable.integrals := by
  intro env hc t hN Φ hΦ
  simp only [rule73_differentiable, rule73, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, List.map_cons, List.map_nil, recEnv, List.mem_cons,
        or_false,
    forall_eq_or_imp, forall_eq, CondF, String.reduceEq, ne_eq, not_false_eq_true,
        Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, true_or, or_true, evalF, evalArgsF, evalBodies, evalFns, eval,
        evalArgs, Defined, DefinedArgs, DefinedArgsF,
    DefinedF, DefinedSomewhere, (dd _)] at hc hN hΦ ⊢
  obtain ⟨-, -, hdu⟩ := hc
  have hN' := hN.mono fun v hv => hv.2
  obtain ⟨-, k2, -⟩ := rd.inner hi hN' (hdu t hN')
  have hk := (eventually_eventually_nhds.2 hN').mono fun v hv => (rd.inner hi hv (hdu v hv)).1
  have h2 : ∀ u : 𝕜, P.pow u ((2 : ℤ) : 𝕜) = u ^ 2 := fun u => by
    rw [K.pow_int]; exact zpow_ofNat u 2
  have hq : ∀ v, I.arctanDefined (I.ext.fn "u" [v]) →
      ((1 : ℤ) : 𝕜) + P.pow (I.ext.fn "u" [v]) ((2 : ℤ) : 𝕜) ≠ 0 := fun v hv => by
    rw [h2, Int.cast_one]; exact ac.ne _ hv
  refine ⟨⟨hN.mono fun v hv => hv.1, ?_⟩, hN', ?_⟩
  · filter_upwards [hN', hk] with v hv hkv
    exact ⟨hkv, ⟨hv.1, .inl ⟨rfl, 2, I.toInt?_cast _, fun h => absurd h (by norm_num)⟩⟩,
      .inl ⟨rfl, -1, I.toInt?_cast _, fun _ => hq v hv.2⟩⟩
  · have ha := ((chain (f := fun v => I.ext.fn "u" [v]) (ac.arctan _ hN'.self_of_nhds.2)
      k2).const_mul (env "b")).const_add (env "a")
    refine ((ha.fun_mul hΦ.1).add ((hΦ.2.const_mul (env "b")).const_mul _)).congr_deriv ?_
    rw [h2]
    push_cast
    rw [K.pow_neg_one]
    ring

theorem rule73_differentiable_v2fractional_real : CRule.HoldsFX rule73_differentiable.heads
    rule73_differentiable .real :=
  ⟨by simp [Supported, rule73_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule73_differentiable_reduction (PowerCalc.realWith E) (ArctanCalc.realWith E)
        (.arctanReal E)
      (readsDerivative_real (by simp [rule73_differentiable.heads]) hE) (readsDifferentiable_real
          (by simp [rule73_differentiable.heads]) hE)⟩

end

end OSR.Rubi.S5_3_7
