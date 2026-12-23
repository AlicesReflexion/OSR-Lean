module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C5.S5_1_6.Stated4
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_1_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule38` where the inner function is differentiable. -/
def rule38_differentiable : CRule := {rule38 with
  id := rule38.id ++ "_differentiable"
  conditions := rule38.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arcsin
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rule38_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule38_differentiable_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (he : ∀ u,
    I.fnDefined .arcsin u → 1 - u ^ 2 ≠ 0)
    (hi : Invertible (I.fn .arcsin) (I.fnDefined .arcsin))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule38_differentiable.conditions rule38_differentiable.body
        rule38_differentiable.result rule38_differentiable.integrals := by
  refine L.reduction_near (derivative% rule38_differentiable) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rule38_differentiable, rule38, List.cons_append, List.nil_append, Conds, CondVal,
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
  have hr := ic.arcsin_root _ hf
  have he1 : 1 + -1 * I.ext.fn "u" [x] ^ 2 = 1 - I.ext.fn "u" [x] ^ 2 := by ring
  have h0 := L.root_ne hr (he _ hf)
  rw [he1]
  refine ⟨⟨k1, ⟨⟨hu, hr⟩, h0⟩⟩, ⟨⟨hu, hf⟩, k2, FnDeriv.arcsin ic hf (he _ hf) rfl⟩, ?_⟩
  simp only [← sub_eq_add_neg]
  ring

theorem rule38_differentiable_v2fractional_complex : CRule.HoldsFX rule38_differentiable.heads
    rule38_differentiable .complex :=
  ⟨by simp [Supported, rule38_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule38_differentiable_reduction (.complexWith E) (InvCalc.complexWith E)
        (fun _ h => Complex.slitPlane_ne_zero h) (.arcsinComplex E)
      (readsDerivative_complex (by simp [rule38_differentiable.heads]) hE)
          (readsDifferentiable_complex (by simp [rule38_differentiable.heads]) hE)⟩

/-- `rule39` where the inner function is differentiable. -/
def rule39_differentiable : CRule := {rule39 with
  id := rule39.id ++ "_differentiable"
  conditions := rule39.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arccos
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rule39_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule39_differentiable_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (he : ∀ u,
    I.fnDefined .arccos u → 1 - u ^ 2 ≠ 0)
    (hi : Invertible (I.fn .arccos) (I.fnDefined .arccos))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule39_differentiable.conditions rule39_differentiable.body
        rule39_differentiable.result rule39_differentiable.integrals := by
  refine L.reduction_near (derivative% rule39_differentiable) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rule39_differentiable, rule39, List.cons_append, List.nil_append, Conds, CondVal,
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
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  have he1 : 1 + -1 * I.ext.fn "u" [x] ^ 2 = 1 - I.ext.fn "u" [x] ^ 2 := by ring
  have h0 := L.root_ne hr (he _ hf)
  rw [he1]
  refine ⟨⟨k1, ⟨⟨hu, hr⟩, h0⟩⟩, ⟨⟨hu, hf⟩, k2, FnDeriv.arccos ic hf (he _ hf) rfl⟩, ?_⟩
  simp only [← sub_eq_add_neg]
  ring

theorem rule39_differentiable_v2fractional_complex : CRule.HoldsFX rule39_differentiable.heads
    rule39_differentiable .complex :=
  ⟨by simp [Supported, rule39_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule39_differentiable_reduction (.complexWith E) (InvCalc.complexWith E)
        (fun _ h => Complex.slitPlane_ne_zero h) (.arccosComplex E)
      (readsDerivative_complex (by simp [rule39_differentiable.heads]) hE)
          (readsDifferentiable_complex (by simp [rule39_differentiable.heads]) hE)⟩

/-- `rule40` where the inner function is differentiable. -/
def rule40_differentiable : CRule := {rule40 with
  id := rule40.id ++ "_differentiable"
  conditions := rule40.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arcsin
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rule40_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule40_differentiable_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (he : ∀ u,
    I.fnDefined .arcsin u → 1 - u ^ 2 ≠ 0)
    (hi : Invertible (I.fn .arcsin) (I.fnDefined .arcsin))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule40_differentiable.conditions rule40_differentiable.body
        rule40_differentiable.result rule40_differentiable.integrals := by
  refine L.reduction_near (derivative% rule40_differentiable) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rule40_differentiable, rule40, List.cons_append, List.nil_append, Conds, CondVal,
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
  have hr := ic.arcsin_root _ hf
  have he1 : 1 + -1 * I.ext.fn "u" [x] ^ 2 = 1 - I.ext.fn "u" [x] ^ 2 := by ring
  have h0 := L.root_ne hr (he _ hf)
  rw [he1]
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := P.pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨⟨hu, hr⟩, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2, FnDeriv.arcsin ic hf
      (he _ hf) rfl⟩, ?_⟩
  simp only [← sub_eq_add_neg]
  linear_combination (P.pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" * (I.fn .arcsin)
      (I.ext.fn "u" [x]))) * mul_inv_cancel₀ hdm

theorem rule40_differentiable_v2fractional_complex : CRule.HoldsFX rule40_differentiable.heads
    rule40_differentiable .complex :=
  ⟨by simp [Supported, rule40_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule40_differentiable_reduction (.complexWith E) (InvCalc.complexWith E)
        (fun _ h => Complex.slitPlane_ne_zero h) (.arcsinComplex E)
      (readsDerivative_complex (by simp [rule40_differentiable.heads]) hE)
          (readsDifferentiable_complex (by simp [rule40_differentiable.heads]) hE)⟩

/-- `rule41` where the inner function is differentiable. -/
def rule41_differentiable : CRule := {rule41 with
  id := rule41.id ++ "_differentiable"
  conditions := rule41.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arccos
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rule41_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule41_differentiable_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (he : ∀ u,
    I.fnDefined .arccos u → 1 - u ^ 2 ≠ 0)
    (hi : Invertible (I.fn .arccos) (I.fnDefined .arccos))
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule41_differentiable.conditions rule41_differentiable.body
        rule41_differentiable.result rule41_differentiable.integrals := by
  refine L.reduction_near (derivative% rule41_differentiable) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rule41_differentiable, rule41, List.cons_append, List.nil_append, Conds, CondVal,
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
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  have he1 : 1 + -1 * I.ext.fn "u" [x] ^ 2 = 1 - I.ext.fn "u" [x] ^ 2 := by ring
  have h0 := L.root_ne hr (he _ hf)
  rw [he1]
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := P.pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨⟨hu, hr⟩, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2, FnDeriv.arccos ic hf
      (he _ hf) rfl⟩, ?_⟩
  simp only [← sub_eq_add_neg]
  linear_combination (P.pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" * (I.fn .arccos)
      (I.ext.fn "u" [x]))) * mul_inv_cancel₀ hdm

theorem rule41_differentiable_v2fractional_complex : CRule.HoldsFX rule41_differentiable.heads
    rule41_differentiable .complex :=
  ⟨by simp [Supported, rule41_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule41_differentiable_reduction (.complexWith E) (InvCalc.complexWith E)
        (fun _ h => Complex.slitPlane_ne_zero h) (.arccosComplex E)
      (readsDerivative_complex (by simp [rule41_differentiable.heads]) hE)
          (readsDifferentiable_complex (by simp [rule41_differentiable.heads]) hE)⟩

end

end OSR.Rubi.S5_1_6
