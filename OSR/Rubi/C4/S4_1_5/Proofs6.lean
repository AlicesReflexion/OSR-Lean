module

public import OSR.Rubi.C4.S4_1_5.Proofs1
public import OSR.Rubi.C4.S4_1_5.Proofs2
public import OSR.Rubi.C4.S4_1_5.Stated
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.1.5: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_1_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule16_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule16_nondegenerate.conditions rule16_nondegenerate.body rule16_nondegenerate.result
      rule16_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule16_nondegenerate, rule16, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hm, ⟨k, rfl⟩, -⟩ := hc
  obtain rfl : m = -(k : 𝕜) := by linear_combination hm
  simp only [L.dom_int, L.dom_neg_int, L.pow_int, L.pow_neg_int] at *
  obtain ⟨hc0, hu⟩ := hF
  have h1 : a + b * I.tan (c + d * x) = (a * I.cos (c + d * x) + b * I.sin (c + d * x)) *
      (I.cos (c + d * x))⁻¹ := by
    rw [L.fn.tan_eq]
    field_simp
  rw [h1, mul_zpow, inv_zpow]
  exact ⟨⟨L.fn.tan_of _ hc0, mul_ne_zero hu (inv_ne_zero hc0)⟩, mul_comm _ _⟩

theorem rule16_nondegenerate_fractional_real : rule16_nondegenerate.HoldsF .real :=
  rule16_nondegenerate_linear Laws.real

theorem rule16_nondegenerate_fractional_complex : rule16_nondegenerate.HoldsF .complex :=
  rule16_nondegenerate_linear Laws.complex

theorem rule21_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body rule21.result
      rule21.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule21, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨h0, ⟨k, rfl⟩, -, -, -, a0, b0⟩ := hc
  obtain ⟨hs, hu⟩ := hF
  have h1 : (a * I.cos (c + d * x) + b * I.sin (c + d * x)) *
      (b * I.cos (c + d * x) + a * I.sin (c + d * x)) = a * b := by
    linear_combination I.sin (c + d * x) * I.cos (c + d * x) * h0 + a * b * L.fn.sq (c + d * x)
  have h2 := mul_ne_zero a0 b0
  rw [← h1] at h2
  have hv := right_ne_zero_of_mul h2
  have hu := left_ne_zero_of_mul h2
  simp only [L.dom_int, L.dom_neg_int, L.pow_int, L.pow_neg_int, ← mul_zpow] at *
  have h3 : (a * b) ^ k = (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k *
      (b * I.cos (c + d * x) + a * I.sin (c + d * x)) ^ k := by rw [← h1, mul_zpow]
  refine ⟨⟨hs, hv⟩, ⟨a0, b0⟩, ?_⟩
  rw [h3]
  have h4 := zpow_ne_zero k hv
  generalize (b * I.cos (c + d * x) + a * I.sin (c + d * x)) ^ k = V at *
  generalize (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k = U at *
  field_simp

theorem rule21_fractional_real : rule21.HoldsF .real :=
  rule21_linear Laws.real

theorem rule21_fractional_complex : rule21.HoldsF .complex :=
  rule21_linear Laws.complex

theorem rule22_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule22.conditions rule22.body rule22.result
      rule22.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule22, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨h0, ⟨k, rfl⟩, -, -, -, a0, b0⟩ := hc
  obtain ⟨hs, hu⟩ := hF
  have h1 : (a * I.cos (c + d * x) + b * I.sin (c + d * x)) *
      (b * I.cos (c + d * x) + a * I.sin (c + d * x)) = a * b := by
    linear_combination I.sin (c + d * x) * I.cos (c + d * x) * h0 + a * b * L.fn.sq (c + d * x)
  have h2 := mul_ne_zero a0 b0
  rw [← h1] at h2
  have hv := right_ne_zero_of_mul h2
  have hu := left_ne_zero_of_mul h2
  simp only [L.dom_int, L.dom_neg_int, L.pow_int, L.pow_neg_int, ← mul_zpow] at *
  have h3 : (a * b) ^ k = (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k *
      (b * I.cos (c + d * x) + a * I.sin (c + d * x)) ^ k := by rw [← h1, mul_zpow]
  refine ⟨⟨hs, hv⟩, ⟨a0, b0⟩, ?_⟩
  rw [h3]
  have h4 := zpow_ne_zero k hv
  generalize (b * I.cos (c + d * x) + a * I.sin (c + d * x)) ^ k = V at *
  generalize (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k = U at *
  field_simp

theorem rule22_fractional_real : rule22.HoldsF .real :=
  rule22_linear Laws.real

theorem rule22_fractional_complex : rule22.HoldsF .complex :=
  rule22_linear Laws.complex

theorem rule40_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule40.conditions rule40.body rule40.result
      rule40.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule40, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨h0, ⟨k, rfl⟩, -, -, -, -, a0, b0⟩ := hc
  obtain ⟨hs, hu⟩ := hF
  have h1 : (a * I.cos (c + d * x) + b * I.sin (c + d * x)) *
      (b * I.cos (c + d * x) + a * I.sin (c + d * x)) = a * b := by
    linear_combination I.sin (c + d * x) * I.cos (c + d * x) * h0 + a * b * L.fn.sq (c + d * x)
  have h2 := mul_ne_zero a0 b0
  rw [← h1] at h2
  have hv := right_ne_zero_of_mul h2
  have hu := left_ne_zero_of_mul h2
  simp only [L.dom_int, L.dom_neg_int, L.pow_int, L.pow_neg_int, ← mul_zpow] at *
  have h3 : (a * b) ^ k = (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k *
      (b * I.cos (c + d * x) + a * I.sin (c + d * x)) ^ k := by rw [← h1, mul_zpow]
  refine ⟨⟨hs, hv⟩, ⟨a0, b0⟩, ?_⟩
  rw [h3]
  have h4 := zpow_ne_zero k hv
  generalize (b * I.cos (c + d * x) + a * I.sin (c + d * x)) ^ k = V at *
  generalize (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k = U at *
  field_simp

theorem rule40_fractional_real : rule40.HoldsF .real :=
  rule40_linear Laws.real

theorem rule40_fractional_complex : rule40.HoldsF .complex :=
  rule40_linear Laws.complex

theorem rule41_source_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule41_source.conditions rule41_source.body rule41_source.result
      rule41_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule41_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨hC, hS⟩, hu⟩ := hF
  have C0 := L.pow.ne_zero _ _ hC
  have S0 := L.pow.ne_zero _ _ hS
  have h1 := L.fn.sq (c + d * x)
  simp only [sub_eq_add_neg, L.dom_sub_one, L.pow_sub_one C0, L.pow_sub_one S0]
  refine ⟨by tauto, by tauto, ?_⟩
  have h0 : a ^ 2 + b ^ 2 ≠ 0 := by tauto
  generalize P.pow (I.cos (c + d * x)) m = p at *
  generalize P.pow (I.sin (c + d * x)) n = q at *
  generalize I.sin (c + d * x) = s at *
  generalize I.cos (c + d * x) = t at *
  field_simp
  linear_combination (p * q * a * b) * h1

theorem rule41_source_fractional_real : rule41_source.HoldsF .real :=
  rule41_source_linear Laws.real

theorem rule41_source_fractional_complex : rule41_source.HoldsF .complex :=
  rule41_source_linear Laws.complex

theorem rule43_source_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule43_source.conditions rule43_source.body rule43_source.result
      rule43_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule43_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨hC, hS⟩, hu⟩ := hF
  have C0 := L.pow.ne_zero _ _ hC
  have S0 := L.pow.ne_zero _ _ hS
  have u0 := L.pow.ne_zero _ _ hu
  have h1 := L.fn.sq (c + d * x)
  simp only [sub_eq_add_neg, L.dom_sub_one, L.pow_sub_one C0, L.pow_sub_one S0, L.dom_add_one,
    L.pow_add_one u0]
  refine ⟨by tauto, by tauto, ?_⟩
  have h0 : a ^ 2 + b ^ 2 ≠ 0 := by tauto
  generalize P.pow (I.cos (c + d * x)) m = p' at *
  generalize P.pow (I.sin (c + d * x)) n = q at *
  generalize P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) p = r at *
  generalize I.sin (c + d * x) = s at *
  generalize I.cos (c + d * x) = t at *
  field_simp
  linear_combination (p' * q * r * a * b) * h1

theorem rule43_source_fractional_real : rule43_source.HoldsF .real :=
  rule43_source_linear Laws.real

theorem rule43_source_fractional_complex : rule43_source.HoldsF .complex :=
  rule43_source_linear Laws.complex

end OSR.Rubi.S4_1_5
