module

public import OSR.Rubi.C4.S4_3_1_2.Proofs1
public import OSR.Rubi.C4.S4_3_1_2.Proofs2
public import OSR.Rubi.C4.S4_3_1_2.Stated
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.3.1.2: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_3_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule25_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule25_nondegenerate.conditions listRule25_nondegenerate.body listRule25_nondegenerate.result
      listRule25_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule25_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b at *
  have b0 : b ≠ 0 := by tauto
  have hp := hF.1.2
  have C0 := L.fn.sec_ne _ hF.1.1
  have h3 : (I.fn .sec (e + f * x)) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    have h4 := L.fn.sq (e + f * x)
    rw [L.fn.sec_eq, L.fn.tan_eq]
    field_simp
    linear_combination -h4
  have T0 := L.fn.tan_of _ C0
  have s0 : I.fn .sec (e + f * x) ≠ 0 := by
    rw [L.fn.sec_eq]
    exact inv_ne_zero C0
  have u0 : d * I.fn .sec (e + f * x) ≠ 0 := L.pow.ne_zero _ _ hp
  have d0 : d ≠ 0 := left_ne_zero_of_mul u0
  have h0 : a ^ 2 + b ^ 2 ≠ 0 := by tauto
  simp only [sub_eq_add_neg, L.pow_sub_ofNat u0, L.dom_sub_ofNat]
  refine ⟨by tauto, by first | tauto | (simp; tauto), ?_⟩
  generalize P.pow (d * I.fn .sec (e + f * x)) m = p at *
  generalize I.fn .sec (e + f * x) = σ at *
  generalize I.tan (e + f * x) = τ at *
  obtain ⟨-, -, z0⟩ := hF
  field_simp
  linear_combination (-(p * b ^ 2)) * h3

theorem listRule25_nondegenerate_fractional_real : listRule25_nondegenerate.HoldsF .real :=
  listRule25_nondegenerate_linear Laws.real

theorem listRule25_nondegenerate_fractional_complex : listRule25_nondegenerate.HoldsF .complex :=
  listRule25_nondegenerate_linear Laws.complex

theorem listRule26_source_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule26_source.conditions listRule26_source.body listRule26_source.result
      listRule26_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule26_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b at *
  have hp := hF.1.2
  have C0 := L.fn.sec_ne _ hF.1.1
  have h3 : (I.fn .sec (e + f * x)) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    have h4 := L.fn.sq (e + f * x)
    rw [L.fn.sec_eq, L.fn.tan_eq]
    field_simp
    linear_combination -h4
  have T0 := L.fn.tan_of _ C0
  have s0 : I.fn .sec (e + f * x) ≠ 0 := by
    rw [L.fn.sec_eq]
    exact inv_ne_zero C0
  have u0 : d * I.fn .sec (e + f * x) ≠ 0 := L.pow.ne_zero _ _ hp
  have d0 : d ≠ 0 := left_ne_zero_of_mul u0
  have h0 : a ^ 2 + b ^ 2 ≠ 0 := by tauto
  simp only [sub_eq_add_neg, L.pow_add_ofNat u0, L.dom_add_ofNat]
  refine ⟨by tauto, by first | tauto | (simp; tauto), ?_⟩
  generalize P.pow (d * I.fn .sec (e + f * x)) m = p at *
  generalize I.fn .sec (e + f * x) = σ at *
  generalize I.tan (e + f * x) = τ at *
  obtain ⟨-, -, z0⟩ := hF
  field_simp
  linear_combination (p * b ^ 2) * h3

theorem listRule26_source_fractional_real : listRule26_source.HoldsF .real :=
  listRule26_source_linear Laws.real

theorem listRule26_source_fractional_complex : listRule26_source.HoldsF .complex :=
  listRule26_source_linear Laws.complex

theorem rule25_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule25_nondegenerate.conditions rule25_nondegenerate.body rule25_nondegenerate.result
      rule25_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule25_nondegenerate, rule25, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b at *
  have b0 : b ≠ 0 := by tauto
  have hp := hF.1.2
  have C0 := L.fn.sec_ne _ hF.1.1
  have h3 : (I.fn .sec (e + f * x)) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    have h4 := L.fn.sq (e + f * x)
    rw [L.fn.sec_eq, L.fn.tan_eq]
    field_simp
    linear_combination -h4
  have T0 := L.fn.tan_of _ C0
  have s0 : I.fn .sec (e + f * x) ≠ 0 := by
    rw [L.fn.sec_eq]
    exact inv_ne_zero C0
  have u0 : I.fn .sec (e + f * x) ≠ 0 := L.pow.ne_zero _ _ hp
  have h0 : a ^ 2 + b ^ 2 ≠ 0 := by tauto
  simp only [sub_eq_add_neg, L.pow_sub_ofNat u0, L.dom_sub_ofNat]
  refine ⟨by tauto, by first | tauto | (simp; tauto), ?_⟩
  generalize P.pow (I.fn .sec (e + f * x)) m = p at *
  generalize I.fn .sec (e + f * x) = σ at *
  generalize I.tan (e + f * x) = τ at *
  obtain ⟨-, -, z0⟩ := hF
  field_simp
  linear_combination (-(p * b ^ 2)) * h3

theorem rule25_nondegenerate_fractional_real : rule25_nondegenerate.HoldsF .real :=
  rule25_nondegenerate_linear Laws.real

theorem rule25_nondegenerate_fractional_complex : rule25_nondegenerate.HoldsF .complex :=
  rule25_nondegenerate_linear Laws.complex

theorem rule26_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result
      rule26.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule26, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b at *
  have hp := hF.1.2
  have C0 := L.fn.sec_ne _ hF.1.1
  have h3 : (I.fn .sec (e + f * x)) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    have h4 := L.fn.sq (e + f * x)
    rw [L.fn.sec_eq, L.fn.tan_eq]
    field_simp
    linear_combination -h4
  have T0 := L.fn.tan_of _ C0
  have s0 : I.fn .sec (e + f * x) ≠ 0 := by
    rw [L.fn.sec_eq]
    exact inv_ne_zero C0
  have u0 : I.fn .sec (e + f * x) ≠ 0 := L.pow.ne_zero _ _ hp
  have h0 : a ^ 2 + b ^ 2 ≠ 0 := by tauto
  simp only [sub_eq_add_neg, L.pow_add_ofNat u0, L.dom_add_ofNat]
  refine ⟨by tauto, by first | tauto | (simp; tauto), ?_⟩
  generalize P.pow (I.fn .sec (e + f * x)) m = p at *
  generalize I.fn .sec (e + f * x) = σ at *
  generalize I.tan (e + f * x) = τ at *
  obtain ⟨-, -, z0⟩ := hF
  field_simp
  linear_combination (p * b ^ 2) * h3

theorem rule26_fractional_real : rule26.HoldsF .real :=
  rule26_linear Laws.real

theorem rule26_fractional_complex : rule26.HoldsF .complex :=
  rule26_linear Laws.complex

end OSR.Rubi.S4_3_1_2
