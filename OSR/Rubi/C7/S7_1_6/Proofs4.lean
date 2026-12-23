module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C7.S7_1_6.Stated4
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_1_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule17` where the inner function is differentiable. -/
def rule17_differentiable : CRule := {rule17 with
  id := rule17.id ++ "_differentiable"
  conditions := rule17.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arcsinh
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rule17_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule17_differentiable_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I)
    (hi : Invertible (I.fn .arcsinh) (I.fnDefined .arcsinh))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule17_differentiable.conditions rule17_differentiable.body
        rule17_differentiable.result rule17_differentiable.integrals := by
  refine L.reduction_near (derivative% rule17_differentiable) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rule17_differentiable, rule17, List.cons_append, List.nil_append, Conds, CondVal,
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
  have hr := ic.arcsinh_root _ hf
  have h0 := L.root_ne hr.1 hr.2
  refine ⟨⟨k1, ⟨⟨hu, hr.1⟩, h0⟩⟩, ⟨⟨hu, hf⟩, k2, FnDeriv.arcsinh ic hf rfl⟩, ?_⟩
  ring

theorem rule17_differentiable_v2fractional_real : CRule.HoldsFX rule17_differentiable.heads
    rule17_differentiable .real :=
  ⟨by simp [Supported, rule17_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule17_differentiable_reduction (.realWith E) (InvCalc.realWith E) (.arcsinhReal E)
      (readsDerivative_real (by simp [rule17_differentiable.heads]) hE) (readsDifferentiable_real
          (by simp [rule17_differentiable.heads]) hE)⟩

theorem rule17_differentiable_v2fractional_complex : CRule.HoldsFX rule17_differentiable.heads
    rule17_differentiable .complex :=
  ⟨by simp [Supported, rule17_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule17_differentiable_reduction (.complexWith E) (InvCalc.complexWith E)
        (.arcsinhComplex E)
      (readsDerivative_complex (by simp [rule17_differentiable.heads]) hE)
          (readsDifferentiable_complex (by simp [rule17_differentiable.heads]) hE)⟩

/-- `rule18` where the inner function is differentiable. -/
def rule18_differentiable : CRule := {rule18 with
  id := rule18.id ++ "_differentiable"
  conditions := rule18.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arcsinh
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rule18_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule18_differentiable_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I)
    (hi : Invertible (I.fn .arcsinh) (I.fnDefined .arcsinh))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule18_differentiable.conditions rule18_differentiable.body
        rule18_differentiable.result rule18_differentiable.integrals := by
  refine L.reduction_near (derivative% rule18_differentiable) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rule18_differentiable, rule18, List.cons_append, List.nil_append, Conds, CondVal,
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
  have hr := ic.arcsinh_root _ hf
  have h0 := L.root_ne hr.1 hr.2
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := P.pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨⟨hu, hr.1⟩, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2,
      FnDeriv.arcsinh ic hf rfl⟩, ?_⟩
  linear_combination (P.pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" *
      (I.fn .arcsinh) (I.ext.fn "u" [x]))) * mul_inv_cancel₀ hdm

theorem rule18_differentiable_v2fractional_real : CRule.HoldsFX rule18_differentiable.heads
    rule18_differentiable .real :=
  ⟨by simp [Supported, rule18_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule18_differentiable_reduction (.realWith E) (InvCalc.realWith E) (.arcsinhReal E)
      (readsDerivative_real (by simp [rule18_differentiable.heads]) hE) (readsDifferentiable_real
          (by simp [rule18_differentiable.heads]) hE)⟩

theorem rule18_differentiable_v2fractional_complex : CRule.HoldsFX rule18_differentiable.heads
    rule18_differentiable .complex :=
  ⟨by simp [Supported, rule18_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule18_differentiable_reduction (.complexWith E) (InvCalc.complexWith E)
        (.arcsinhComplex E)
      (readsDerivative_complex (by simp [rule18_differentiable.heads]) hE)
          (readsDifferentiable_complex (by simp [rule18_differentiable.heads]) hE)⟩

end

end OSR.Rubi.S7_1_6
