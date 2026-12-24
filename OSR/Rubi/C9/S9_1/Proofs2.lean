module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C9.S9_1.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionDerivative

@[expose] public section
noncomputable section

/-! # Rubi section 9.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S9_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule4_reduction [CharZero 𝕜] (L : Laws I P) 
    (rd : ReadsDerivative I) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.reduction_near (derivative% rule4) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule4, List.cons_append, List.nil_append, Conds, CondVal, CondF, Doms, Dom, val,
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
  obtain ⟨hN1, hg⟩ := (rd.dom _ _).1 hF.2
  obtain ⟨k1, k2⟩ := rd.at hN1 hg
  exact ⟨hN1.self_of_nhds, ⟨hN1.self_of_nhds, k2, hN1⟩, by ring⟩

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads, Heads.derivative],
    fun E hE => rule4_reduction (.realWith E)
      (readsDerivative_real (by simp [rule4.heads]) hE)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads, Heads.derivative],
    fun E hE => rule4_reduction (.complexWith E)
      (readsDerivative_complex (by simp [rule4.heads]) hE)⟩

theorem rule5_reduction [CharZero 𝕜] (L : Laws I P) 
    (rd : ReadsDerivative I) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
  refine L.reduction_near (derivative% rule5) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule5, List.cons_append, List.nil_append, Conds, CondVal, CondF, Doms, Dom, val,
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
  obtain ⟨hN1, hg⟩ := (rd.dom _ _).1 hF.2
  obtain ⟨k1, k2⟩ := rd.at hN1 hg
  exact ⟨hN1.self_of_nhds, ⟨hN1.self_of_nhds, k2, hN1⟩, by ring⟩

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads, Heads.derivative],
    fun E hE => rule5_reduction (.realWith E)
      (readsDerivative_real (by simp [rule5.heads]) hE)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads, Heads.derivative],
    fun E hE => rule5_reduction (.complexWith E)
      (readsDerivative_complex (by simp [rule5.heads]) hE)⟩

theorem rule2_reduction [CharZero 𝕜] (L : Laws I P) (B : ExpBase I P) 
    (rd : ReadsDerivative I) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.reduction_exp (derivative% rule2) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule2, List.cons_append, List.nil_append, Conds, CondVal, CondF, Doms, Dom, val,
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

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads, Heads.derivative],
    fun E hE => rule2_reduction (.realWith E) (.real E)
      (readsDerivative_real (by simp [rule2.heads]) hE)⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads, Heads.derivative],
    fun E hE => rule2_reduction (.complexWith E) (.complex E)
      (readsDerivative_complex (by simp [rule2.heads]) hE)⟩

end

end OSR.Rubi.S9_1
