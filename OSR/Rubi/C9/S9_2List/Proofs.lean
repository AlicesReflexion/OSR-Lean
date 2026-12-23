module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C9.S9_2List.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 9.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S9_2List

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule6_reduction [CharZero 𝕜] (L : Laws I P) 
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" listRule6.conditions listRule6.body listRule6.result
        listRule6.integrals := by
  refine L.reduction_near (derivative% listRule6) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule6, List.cons_append, List.nil_append, Conds, CondVal, CondF, Doms, Dom, val,
      withHoles,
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
  obtain ⟨k1, k2⟩ := rd.at hN ((dd _).1 hc.1.2 x hN)
  refine ⟨k1, ⟨⟨⟨hF, hc.2⟩, hc.2⟩, k2, hN⟩, ?_⟩
  linear_combination I.sin (env "a" + env "b" * x) * I.ext.fn "g" [x] * mul_inv_cancel₀ hc.2

theorem listRule6_v2fractional_real : CRule.HoldsFX listRule6.heads listRule6 .real :=
  ⟨by simp [Supported, listRule6.heads, Heads.derivative, Heads.differentiable],
    fun E hE => listRule6_reduction (.realWith E)
      (readsDerivative_real (by simp [listRule6.heads]) hE) (readsDifferentiable_real (by simp
          [listRule6.heads]) hE)⟩

theorem listRule6_v2fractional_complex : CRule.HoldsFX listRule6.heads listRule6 .complex :=
  ⟨by simp [Supported, listRule6.heads, Heads.derivative, Heads.differentiable],
    fun E hE => listRule6_reduction (.complexWith E)
      (readsDerivative_complex (by simp [listRule6.heads]) hE) (readsDifferentiable_complex
          (by simp [listRule6.heads]) hE)⟩

theorem listRule7_reduction [CharZero 𝕜] (L : Laws I P) 
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" listRule7.conditions listRule7.body listRule7.result
        listRule7.integrals := by
  refine L.reduction_near (derivative% listRule7) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule7, List.cons_append, List.nil_append, Conds, CondVal, CondF, Doms, Dom, val,
      withHoles,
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
  obtain ⟨k1, k2⟩ := rd.at hN ((dd _).1 hc.1.2 x hN)
  refine ⟨k1, ⟨⟨⟨hF, hc.2⟩, hc.2⟩, k2, hN⟩, ?_⟩
  linear_combination I.cos (env "a" + env "b" * x) * I.ext.fn "g" [x] * mul_inv_cancel₀ hc.2

theorem listRule7_v2fractional_real : CRule.HoldsFX listRule7.heads listRule7 .real :=
  ⟨by simp [Supported, listRule7.heads, Heads.derivative, Heads.differentiable],
    fun E hE => listRule7_reduction (.realWith E)
      (readsDerivative_real (by simp [listRule7.heads]) hE) (readsDifferentiable_real (by simp
          [listRule7.heads]) hE)⟩

theorem listRule7_v2fractional_complex : CRule.HoldsFX listRule7.heads listRule7 .complex :=
  ⟨by simp [Supported, listRule7.heads, Heads.derivative, Heads.differentiable],
    fun E hE => listRule7_reduction (.complexWith E)
      (readsDerivative_complex (by simp [listRule7.heads]) hE) (readsDifferentiable_complex
          (by simp [listRule7.heads]) hE)⟩

theorem listRule2_reduction [CharZero 𝕜] (L : Laws I P) (B : ExpBase I P) 
    (rd : ReadsDerivative I) :
    AntiderivRecHoldsF I P "x" listRule2.conditions listRule2.body listRule2.result
        listRule2.integrals := by
  refine L.reduction_exp (derivative% listRule2) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule2, List.cons_append, List.nil_append, Conds, CondVal, CondF, Doms, Dom, val,
      withHoles,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, Smooth, ExpSmooth, Bool.and_self,
    evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
        DefinedF,
    DefinedSomewhere, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  obtain ⟨hl, hpF⟩ := B.defined (env "F") (env "a") (env "b") 0 x
    (hN.mono fun v h => by simpa only [zero_mul, add_zero] using h.1.1) (.inl hc.2.1)
  have hq := L.shift (v := env "c" * P.pow (env "F") (env "a" + env "b" * x)) (e := env "p" + -1)
    (r := P.pow (env "c" * P.pow (env "F") (env "a" + env "b" * x)) (env "p") *
      (env "c" * P.pow (env "F") (env "a" + env "b" * x))⁻¹) 1 (-1) hF.1.2 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_one])
  have hX := mul_inv_cancel₀ (L.pow.ne_zero _ _ hF.1.2)
  simp only [hq.2]
  obtain ⟨hN1, hg⟩ := (rd.dom _ _).1 hF.2.2
  obtain ⟨k1, k2⟩ := rd.at hN1 hg
  refine ⟨⟨hF.1, hN1.self_of_nhds⟩, ⟨⟨⟨hF.1, hN1.self_of_nhds⟩, hl⟩, ⟨k2, hN1⟩, rfl, hl, hpF⟩, ?_⟩
  linear_combination env "p" * P.pow (env "c" * P.pow (env "F") (env "a" + env "b" * x))
      (env "p") * I.ln (env "F") * env "b" * I.ext.fn "g" [x] * hX

theorem listRule2_v2fractional_real : CRule.HoldsFX listRule2.heads listRule2 .real :=
  ⟨by simp [Supported, listRule2.heads, Heads.derivative],
    fun E hE => listRule2_reduction (.realWith E) (.real E)
      (readsDerivative_real (by simp [listRule2.heads]) hE)⟩

theorem listRule2_v2fractional_complex : CRule.HoldsFX listRule2.heads listRule2 .complex :=
  ⟨by simp [Supported, listRule2.heads, Heads.derivative],
    fun E hE => listRule2_reduction (.complexWith E) (.complex E)
      (readsDerivative_complex (by simp [listRule2.heads]) hE)⟩

theorem listRule3_reduction [CharZero 𝕜] (L : Laws I P) (B : ExpBase I P) 
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" listRule3.conditions listRule3.body listRule3.result
        listRule3.integrals := by
  refine L.reduction_exp (derivative% listRule3) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule3, List.cons_append, List.nil_append, Conds, CondVal, CondF, Doms, Dom, val,
      withHoles,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, Smooth, ExpSmooth, Bool.and_self,
    evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
        DefinedF,
    DefinedSomewhere, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  obtain ⟨hl, hpF⟩ := B.defined (env "F") (env "a") (env "b") 0 x
    (hN.mono fun v h => by simpa only [zero_mul, add_zero] using h.1.1) (.inl hc.2.2.1)
  have hq := L.shift (v := env "c" * P.pow (env "F") (env "a" + env "b" * x)) (e := env "p" + -1)
    (r := P.pow (env "c" * P.pow (env "F") (env "a" + env "b" * x)) (env "p") *
      (env "c" * P.pow (env "F") (env "a" + env "b" * x))⁻¹) 1 (-1) hF.1.2 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_one])
  have hX := mul_inv_cancel₀ (L.pow.ne_zero _ _ hF.1.2)
  simp only [hq.2]
  have hN1 := hN.mono fun _ h => h.2
  obtain ⟨k1, k2⟩ := rd.at hN1 ((dd _).1 hc.1.2 x hN1)
  have hd := mul_ne_zero (mul_ne_zero hc.2.2.1 hc.2.2.2.1) (B.ln_ne _ hl hc.2.2.2.2)
  refine ⟨⟨hF.1, k1⟩, ⟨⟨⟨⟨hF.1, hF.2⟩, hl, hd⟩, hl, hd⟩, ⟨k2, hN1⟩, rfl, hl, hpF⟩, ?_⟩
  linear_combination env "p" * P.pow (env "c" * P.pow (env "F") (env "a" + env "b" * x))
      (env "p") * I.ln (env "F") * env "b" * I.ext.fn "g" [x] *
      (env "b" * env "p" * I.ln (env "F"))⁻¹ * hX +
    P.pow (env "c" * P.pow (env "F") (env "a" + env "b" * x)) (env "p") * I.ext.fn "g"
        [x] * mul_inv_cancel₀ hd

theorem listRule3_v2fractional_real : CRule.HoldsFX listRule3.heads listRule3 .real :=
  ⟨by simp [Supported, listRule3.heads, Heads.derivative, Heads.differentiable],
    fun E hE => listRule3_reduction (.realWith E) (.real E)
      (readsDerivative_real (by simp [listRule3.heads]) hE) (readsDifferentiable_real (by simp
          [listRule3.heads]) hE)⟩

theorem listRule3_v2fractional_complex : CRule.HoldsFX listRule3.heads listRule3 .complex :=
  ⟨by simp [Supported, listRule3.heads, Heads.derivative, Heads.differentiable],
    fun E hE => listRule3_reduction (.complexWith E) (.complex E)
      (readsDerivative_complex (by simp [listRule3.heads]) hE) (readsDifferentiable_complex
          (by simp [listRule3.heads]) hE)⟩

end

end OSR.Rubi.S9_2List
