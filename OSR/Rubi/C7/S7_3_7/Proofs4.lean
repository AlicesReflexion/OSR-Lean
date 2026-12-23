module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C7.S7_3_7.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule69` where the inner function is differentiable. -/
def rule69_differentiable : CRule := {rule69 with
  id := rule69.id ++ "_differentiable"
  conditions := rule69.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arctanh
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rule69_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule69_differentiable_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I)
    (hi : Invertible (I.fn .arctanh) (I.fnDefined .arctanh))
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
  have hcd := hc.2.2.2.2.2
  have H1 := hc.1
  have H2 := hc.2.1
  have hP := hF.1
  have hF' := hF.2
  have hN' := hN.mono fun v h => h.2
  have hf := hF'.2
  have hu := hF'.1
  obtain ⟨k1, k2⟩ := rd.inner hi hN' ((dd _).1 hcd x hN')
  have h0 : 1 + -1 * I.ext.fn "u" [x] ^ 2 ≠ 0 := fun h => ic.arctanh_ne _ hf
      (by linear_combination h)
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := P.pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨hu, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2, FnDeriv.arctanh ic hf rfl⟩, ?_⟩
  linear_combination (P.pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" *
      (I.fn .arctanh) (I.ext.fn "u" [x]))) * mul_inv_cancel₀ hdm

theorem rule69_differentiable_v2fractional_real : CRule.HoldsFX rule69_differentiable.heads
    rule69_differentiable .real :=
  ⟨by simp [Supported, rule69_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule69_differentiable_reduction (.realWith E) (InvCalc.realWith E) (.arctanhReal E)
      (readsDerivative_real (by simp [rule69_differentiable.heads]) hE) (readsDifferentiable_real
          (by simp [rule69_differentiable.heads]) hE)⟩

theorem rule69_differentiable_v2fractional_complex : CRule.HoldsFX rule69_differentiable.heads
    rule69_differentiable .complex :=
  ⟨by simp [Supported, rule69_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule69_differentiable_reduction (.complexWith E) (InvCalc.complexWith E)
        (.arctanhComplex E)
      (readsDerivative_complex (by simp [rule69_differentiable.heads]) hE)
          (readsDifferentiable_complex (by simp [rule69_differentiable.heads]) hE)⟩

/-- `rule70` where the inner function is differentiable. -/
def rule70_differentiable : CRule := {rule70 with
  id := rule70.id ++ "_differentiable"
  conditions := rule70.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arctanh
      (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))]) (.args [])]}

noncomputable def rule70_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule70_differentiable_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I)
    (hi : Invertible (I.fn .arctanh) (I.fnDefined .arctanh))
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
  have hcd := hc.2.2.2.2.2
  have H1 := hc.1
  have H2 := hc.2.1
  have hP := hF.1
  have hF' := hF.2
  have hN' := hN.mono fun v h => h.2
  have hf := hF'.2
  have hu := hF'.1.1
  obtain ⟨k1, k2⟩ := rd.inner_inv hi hN' ((dd _).1 hcd x hN')
  have hu0 : I.ext.fn "u" [x] ≠ 0 := hF'.1.2
  have hw : 1 - (I.ext.fn "u" [x])⁻¹ ^ 2 ≠ 0 := ic.arctanh_ne _ hf
  have h0 : 1 + -1 * I.ext.fn "u" [x] ^ 2 ≠ 0 := by
    intro h
    refine hw ?_
    field_simp
    linear_combination -1 * h
  have e1 : (1 + -(I.ext.fn "u" [x])⁻¹ ^ 2)⁻¹ * (-1 * (I.ext.fn "u" [x] ^ 2)⁻¹) =
      (1 + -1 * I.ext.fn "u" [x] ^ 2)⁻¹ := by
    have h1 : I.ext.fn "u" [x] ^ 2 - 1 ≠ 0 := fun h => h0 (by linear_combination -1 * h)
    rw [show 1 + -(I.ext.fn "u" [x])⁻¹ ^ 2 = (I.ext.fn "u" [x] ^ 2 - 1) * (I.ext.fn "u"
        [x] ^ 2)⁻¹ by field_simp; ring,
      show 1 + -1 * I.ext.fn "u" [x] ^ 2 = -(I.ext.fn "u" [x] ^ 2 - 1) by ring]
    field_simp
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := P.pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨hu, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2, FnDeriv.arctanh ic hf rfl⟩, ?_⟩
  linear_combination (P.pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" *
      (I.fn .arctanh) (I.ext.fn "u" [x])⁻¹)) * mul_inv_cancel₀ hdm +
    P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x) * env "b" * (env "d" *
        (env "m" + 1))⁻¹ *
      I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [x] * e1

theorem rule70_differentiable_v2fractional_real : CRule.HoldsFX rule70_differentiable.heads
    rule70_differentiable .real :=
  ⟨by simp [Supported, rule70_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule70_differentiable_reduction (.realWith E) (InvCalc.realWith E) (.arctanhReal E)
      (readsDerivative_real (by simp [rule70_differentiable.heads]) hE) (readsDifferentiable_real
          (by simp [rule70_differentiable.heads]) hE)⟩

theorem rule70_differentiable_v2fractional_complex : CRule.HoldsFX rule70_differentiable.heads
    rule70_differentiable .complex :=
  ⟨by simp [Supported, rule70_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule70_differentiable_reduction (.complexWith E) (InvCalc.complexWith E)
        (.arctanhComplex E)
      (readsDerivative_complex (by simp [rule70_differentiable.heads]) hE)
          (readsDifferentiable_complex (by simp [rule70_differentiable.heads]) hE)⟩

end

end OSR.Rubi.S7_3_7
