module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C7.S7_2_6.Stated4
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_2_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule22` where the inner function is differentiable. -/
def rule22_differentiable : CRule := {rule22 with
  id := rule22.id ++ "_differentiable"
  conditions := rule22.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arccosh
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rule22_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule22_differentiable_reduction [CharZero 𝕜] (L : Laws I P) (cc : CoshCalc I) (he : ∀ u,
    I.fnDefined .arccosh u → -1 + u ≠ 0)
    (hi : Invertible (I.fn .arccosh) (I.fnDefined .arccosh))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule22_differentiable.conditions rule22_differentiable.body
        rule22_differentiable.result rule22_differentiable.integrals := by
  refine L.reduction_near (derivative% rule22_differentiable) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rule22_differentiable, rule22, List.cons_append, List.nil_append, Conds, CondVal,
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
  obtain ⟨hr1, hr2, hr3⟩ := cc.root _ hf
  have h0 := mul_ne_zero (L.root_ne hr1 (he _ hf)) (L.root_ne hr2 hr3)
  refine ⟨⟨k1, ⟨⟨⟨hu, hr1⟩, hu, hr2⟩, h0⟩⟩, ⟨⟨hu, hf⟩, k2, FnDeriv.arccosh cc hf (he _ hf) rfl⟩, ?_⟩
  ring

theorem rule22_differentiable_v2fractional_complex : CRule.HoldsFX rule22_differentiable.heads
    rule22_differentiable .complex :=
  ⟨by simp [Supported, rule22_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule22_differentiable_reduction (.complexWith E) (CoshCalc.complexWith E)
        (fun u h => fun h0 => Complex.slitPlane_ne_zero h (by linear_combination h0))
        (.arccoshComplex E)
      (readsDerivative_complex (by simp [rule22_differentiable.heads]) hE)
          (readsDifferentiable_complex (by simp [rule22_differentiable.heads]) hE)⟩

/-- `rule23` where the inner function is differentiable. -/
def rule23_differentiable : CRule := {rule23 with
  id := rule23.id ++ "_differentiable"
  conditions := rule23.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arccosh
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rule23_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule23_differentiable_reduction [CharZero 𝕜] (L : Laws I P) (cc : CoshCalc I) (he : ∀ u,
    I.fnDefined .arccosh u → -1 + u ≠ 0)
    (hi : Invertible (I.fn .arccosh) (I.fnDefined .arccosh))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule23_differentiable.conditions rule23_differentiable.body
        rule23_differentiable.result rule23_differentiable.integrals := by
  refine L.reduction_near (derivative% rule23_differentiable) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rule23_differentiable, rule23, List.cons_append, List.nil_append, Conds, CondVal,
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
  obtain ⟨hr1, hr2, hr3⟩ := cc.root _ hf
  have h0 := mul_ne_zero (L.root_ne hr1 (he _ hf)) (L.root_ne hr2 hr3)
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := P.pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨⟨⟨hu, hr1⟩, hu, hr2⟩, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2,
      FnDeriv.arccosh cc hf (he _ hf) rfl⟩, ?_⟩
  linear_combination (P.pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" *
      (I.fn .arccosh) (I.ext.fn "u" [x]))) * mul_inv_cancel₀ hdm

theorem rule23_differentiable_v2fractional_complex : CRule.HoldsFX rule23_differentiable.heads
    rule23_differentiable .complex :=
  ⟨by simp [Supported, rule23_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule23_differentiable_reduction (.complexWith E) (CoshCalc.complexWith E)
        (fun u h => fun h0 => Complex.slitPlane_ne_zero h (by linear_combination h0))
        (.arccoshComplex E)
      (readsDerivative_complex (by simp [rule23_differentiable.heads]) hE)
          (readsDifferentiable_complex (by simp [rule23_differentiable.heads]) hE)⟩

end

end OSR.Rubi.S7_2_6
