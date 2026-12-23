module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C5.S5_3_7.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_3_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule71` where the inner function is differentiable. -/
def rule71_differentiable : CRule := {rule71 with
  id := rule71.id ++ "_differentiable"
  conditions := rule71.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arctan
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rule71_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule71_differentiable_reduction [CharZero 𝕜] (L : Laws I P) (ac : ArctanCalc I)
    (hi : Invertible I.arctan I.arctanDefined)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule71_differentiable.conditions rule71_differentiable.body
        rule71_differentiable.result rule71_differentiable.integrals := by
  refine L.reduction_near (derivative% rule71_differentiable) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rule71_differentiable, rule71, List.cons_append, List.nil_append, Conds, CondVal,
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
  have h0 := ac.ne _ hf
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := P.pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨hu, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2, FnDeriv.arctan ac hf rfl⟩, ?_⟩
  linear_combination (P.pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" * I.arctan
      (I.ext.fn "u" [x]))) * mul_inv_cancel₀ hdm

theorem rule71_differentiable_v2fractional_real : CRule.HoldsFX rule71_differentiable.heads
    rule71_differentiable .real :=
  ⟨by simp [Supported, rule71_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule71_differentiable_reduction (.realWith E) (ArctanCalc.realWith E)
        (.arctanReal E)
      (readsDerivative_real (by simp [rule71_differentiable.heads]) hE) (readsDifferentiable_real
          (by simp [rule71_differentiable.heads]) hE)⟩

/-- `rule72` where the inner function is differentiable. -/
def rule72_differentiable : CRule := {rule72 with
  id := rule72.id ++ "_differentiable"
  conditions := rule72.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arctan
      (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))]) (.args [])]}

noncomputable def rule72_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule72_differentiable_reduction [CharZero 𝕜] (L : Laws I P) (ac : ArctanCalc I)
    (hi : Invertible I.arctan I.arctanDefined)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule72_differentiable.conditions rule72_differentiable.body
        rule72_differentiable.result rule72_differentiable.integrals := by
  refine L.reduction_near (derivative% rule72_differentiable) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rule72_differentiable, rule72, List.cons_append, List.nil_append, Conds, CondVal,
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
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := P.pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨hu, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2, FnDeriv.arctan ac hf rfl⟩, ?_⟩
  linear_combination (P.pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" * I.arctan
      (I.ext.fn "u" [x])⁻¹)) * mul_inv_cancel₀ hdm +
    P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x) * env "b" * (env "d" *
        (env "m" + 1))⁻¹ *
      I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [x] * e1

theorem rule72_differentiable_v2fractional_real : CRule.HoldsFX rule72_differentiable.heads
    rule72_differentiable .real :=
  ⟨by simp [Supported, rule72_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule72_differentiable_reduction (.realWith E) (ArctanCalc.realWith E)
        (.arctanReal E)
      (readsDerivative_real (by simp [rule72_differentiable.heads]) hE) (readsDifferentiable_real
          (by simp [rule72_differentiable.heads]) hE)⟩

end

end OSR.Rubi.S5_3_7
