module

public import OSR.Rubi.C4.S4_3_2_1.Stated
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigonometricRadicands

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.3.2.1: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_3_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule53_linear [CharZero 𝕜] (L : TrigNear I P) :
    AntiderivRecHoldsF I P "x" rule53.conditions rule53.body rule53.result
      rule53.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds.1
  simp only [rule53, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, Away] at hN hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have h0 := L.tan_ne' (by tauto) (hN.mono fun y hy => (by tauto : I.rootDefined (a + b * I.tan (e + f * y)) 2)) (fun hb => absurd hb (by tauto))
    (by tauto)
  have hr := L.root_ne (by tauto) h0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hN
  generalize I.tan (e + f * x) = τ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * τ) (by assumption)
  generalize I.root (a + b * τ) 2 = r1 at *
  field_simp
  simp only [q1]
  ring1

theorem rule53_fractional_real : rule53.HoldsF .real :=
  rule53_linear TrigNear.real

theorem rule53_fractional_complex : rule53.HoldsF .complex :=
  rule53_linear TrigNear.complex

theorem rule53_listRule50_linear [CharZero 𝕜] (L : TrigNear I P) :
    AntiderivRecHoldsF I P "x" rule53_listRule50.conditions rule53_listRule50.body rule53_listRule50.result
      rule53_listRule50.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds.1
  simp only [rule53_listRule50, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, Away] at hN hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have h0 := L.tan_ne' (by tauto) (hN.mono fun y hy => (by tauto : I.rootDefined (a + b * I.tan (e + f * y)) 2)) (fun hb => absurd hb (by tauto))
    (by tauto)
  have hr := L.root_ne (by tauto) h0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hN
  generalize I.tan (e + f * x) = τ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * τ) (by assumption)
  generalize I.root (a + b * τ) 2 = r1 at *
  field_simp
  simp only [q1]
  ring1

theorem rule53_listRule50_fractional_real : rule53_listRule50.HoldsF .real :=
  rule53_listRule50_linear TrigNear.real

theorem rule53_listRule50_fractional_complex : rule53_listRule50.HoldsF .complex :=
  rule53_listRule50_linear TrigNear.complex

end OSR.Rubi.S4_3_2_1
