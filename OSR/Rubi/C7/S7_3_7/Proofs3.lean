module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C7.S7_3_7.Stated2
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

/-- `rule67` where the inner function is differentiable. -/
def rule67_differentiable : CRule := {rule67 with
  id := rule67.id ++ "_differentiable"
  conditions := rule67.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arctanh
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rule67_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule67_differentiable_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I)
    (hi : Invertible (I.fn .arctanh) (I.fnDefined .arctanh))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule67_differentiable.conditions rule67_differentiable.body
        rule67_differentiable.result rule67_differentiable.integrals := by
  refine L.reduction_near (derivative% rule67_differentiable) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rule67_differentiable, rule67, List.cons_append, List.nil_append, Conds, CondVal,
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
  have h0 : 1 + -1 * I.ext.fn "u" [x] ^ 2 ≠ 0 := fun h => ic.arctanh_ne _ hf
      (by linear_combination h)
  refine ⟨⟨k1, ⟨hu, h0⟩⟩, ⟨⟨hu, hf⟩, k2, FnDeriv.arctanh ic hf rfl⟩, ?_⟩
  ring

theorem rule67_differentiable_v2fractional_real : CRule.HoldsFX rule67_differentiable.heads
    rule67_differentiable .real :=
  ⟨by simp [Supported, rule67_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule67_differentiable_reduction (.realWith E) (InvCalc.realWith E) (.arctanhReal E)
      (readsDerivative_real (by simp [rule67_differentiable.heads]) hE) (readsDifferentiable_real
          (by simp [rule67_differentiable.heads]) hE)⟩

theorem rule67_differentiable_v2fractional_complex : CRule.HoldsFX rule67_differentiable.heads
    rule67_differentiable .complex :=
  ⟨by simp [Supported, rule67_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule67_differentiable_reduction (.complexWith E) (InvCalc.complexWith E)
        (.arctanhComplex E)
      (readsDerivative_complex (by simp [rule67_differentiable.heads]) hE)
          (readsDifferentiable_complex (by simp [rule67_differentiable.heads]) hE)⟩

/-- `rule68` where the inner function is differentiable. -/
def rule68_differentiable : CRule := {rule68 with
  id := rule68.id ++ "_differentiable"
  conditions := rule68.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arctanh
      (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))]) (.args [])]}

noncomputable def rule68_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule68_differentiable_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I)
    (hi : Invertible (I.fn .arctanh) (I.fnDefined .arctanh))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule68_differentiable.conditions rule68_differentiable.body
        rule68_differentiable.result rule68_differentiable.integrals := by
  refine L.reduction_near (derivative% rule68_differentiable) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rule68_differentiable, rule68, List.cons_append, List.nil_append, Conds, CondVal,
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
  refine ⟨⟨k1, hu, h0⟩, ⟨hF, k2, FnDeriv.arctanh ic hf rfl⟩, ?_⟩
  linear_combination x * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [x] * e1

theorem rule68_differentiable_v2fractional_real : CRule.HoldsFX rule68_differentiable.heads
    rule68_differentiable .real :=
  ⟨by simp [Supported, rule68_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule68_differentiable_reduction (.realWith E) (InvCalc.realWith E) (.arctanhReal E)
      (readsDerivative_real (by simp [rule68_differentiable.heads]) hE) (readsDifferentiable_real
          (by simp [rule68_differentiable.heads]) hE)⟩

theorem rule68_differentiable_v2fractional_complex : CRule.HoldsFX rule68_differentiable.heads
    rule68_differentiable .complex :=
  ⟨by simp [Supported, rule68_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule68_differentiable_reduction (.complexWith E) (InvCalc.complexWith E)
        (.arctanhComplex E)
      (readsDerivative_complex (by simp [rule68_differentiable.heads]) hE)
          (readsDifferentiable_complex (by simp [rule68_differentiable.heads]) hE)⟩

end

end OSR.Rubi.S7_3_7
