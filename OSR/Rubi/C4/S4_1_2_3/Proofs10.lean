module

public import OSR.Rubi.C4.S4_1_2_3.Proofs1
public import OSR.Rubi.C4.S4_1_2_3.Stated
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigonometricRadicands

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.1.2.3: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_1_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_source_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule11_source.conditions rule11_source.body rule11_source.result
      rule11_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule11_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.sin (e + f * x) = s at *
  casesm* _ ∧ _
  have q1 := L.root_sq (g * s) (by assumption)
  generalize I.root (g * s) 2 = r1 at *
  have q2 := L.root_sq (a + b * s) (by assumption)
  generalize I.root (a + b * s) 2 = r2 at *
  field_simp
  simp only [q1, q2]
  ring1

theorem rule11_source_fractional_real : rule11_source.HoldsF .real :=
  rule11_source_linear Laws.real

theorem rule11_source_fractional_complex : rule11_source.HoldsF .complex :=
  rule11_source_linear Laws.complex

theorem rule15_source_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule15_source.conditions rule15_source.body rule15_source.result
      rule15_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule15_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have c0 : c ≠ 0 := by
    rintro rfl
    exact hc.1 (by linear_combination -hc.2.2)
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.sin (e + f * x) = s at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * s) (by assumption)
  generalize I.root (a + b * s) 2 = r1 at *
  have q2 := L.root_sq (c + d * s) (by assumption)
  generalize I.root (c + d * s) 2 = r2 at *
  field_simp
  simp only [q1, q2]
  ring1

theorem rule15_source_fractional_real : rule15_source.HoldsF .real :=
  rule15_source_linear Laws.real

theorem rule15_source_fractional_complex : rule15_source.HoldsF .complex :=
  rule15_source_linear Laws.complex

theorem rule8_nondegenerate_linear [CharZero 𝕜] (L : TrigNear I P) :
    AntiderivRecHoldsF I P "x" rule8_nondegenerate.conditions rule8_nondegenerate.body rule8_nondegenerate.result
      rule8_nondegenerate.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds.1
  simp only [rule8_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, Away] at hN hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have h0 := L.sin_ne (hN.mono fun y hy => (by tauto : I.rootDefined (a + b * I.sin (e + f * y)) 2)) (by tauto)
    (by tauto)
  have hr := L.root_ne (by tauto) h0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hN
  generalize I.sin (e + f * x) = s at *
  casesm* _ ∧ _
  have k1 : c + s * d ≠ 0 := by rw [mul_comm s]; assumption
  have q1 := L.root_sq (a + b * s) (by assumption)
  generalize I.root (a + b * s) 2 = r1 at *
  field_simp
  simp only [q1]
  ring1

theorem rule8_nondegenerate_fractional_real : rule8_nondegenerate.HoldsF .real :=
  rule8_nondegenerate_linear TrigNear.real

theorem rule8_nondegenerate_fractional_complex : rule8_nondegenerate.HoldsF .complex :=
  rule8_nondegenerate_linear TrigNear.complex

end OSR.Rubi.S4_1_2_3
