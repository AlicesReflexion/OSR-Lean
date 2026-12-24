module

public import OSR.Rubi.C4.S4_7_9.Proofs1
public import OSR.Rubi.C4.S4_7_9.Proofs2
public import OSR.Rubi.C4.S4_7_9.Proofs3
public import OSR.Rubi.C4.S4_7_9.Proofs4
public import OSR.Rubi.C4.S4_7_9.Stated
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.7.9: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_7_9

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule19_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result
      rule19.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule19, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨-, -, h0, -⟩ := hc
  obtain ⟨⟨hm, hs, hn⟩, hu⟩ := hF
  have C0 := L.fn.sec_ne _ hs
  have s0 := L.pow.ne_zero _ _ hn
  have h1 : I.fn .sec (c + d * x) ^ 2 * (1 - I.sin (c + d * x) ^ 2) = 1 := by
    have h2 := L.fn.sq (c + d * x)
    rw [L.fn.sec_eq]
    field_simp
    linear_combination -h2
  simp only [sub_eq_add_neg n 2, L.dom_sub_ofNat, L.pow_sub_ofNat s0]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (e + f * x) m = p at *
  generalize P.pow (I.fn .sec (c + d * x)) n = q at *
  generalize I.fn .sec (c + d * x) = σ at *
  generalize I.sin (c + d * x) = s at *
  have h3 : b ^ 2 * (σ ^ 2)⁻¹ = b ^ 2 - b ^ 2 * s ^ 2 := by
    field_simp
    linear_combination (-(b ^ 2)) * h1
  field_simp
  linear_combination (b ^ 2 * p * q) * h1

theorem rule19_fractional_real : rule19.HoldsF .real :=
  rule19_linear Laws.real

theorem rule19_fractional_complex : rule19.HoldsF .complex :=
  rule19_linear Laws.complex

theorem rule20_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result
      rule20.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule20, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨-, -, h0, -⟩ := hc
  obtain ⟨⟨hm, hs, hn⟩, hu⟩ := hF
  have C0 := L.fn.csc_ne _ hs
  have s0 := L.pow.ne_zero _ _ hn
  have h1 : I.fn .csc (c + d * x) ^ 2 * (1 - I.cos (c + d * x) ^ 2) = 1 := by
    have h2 := L.fn.sq (c + d * x)
    rw [L.fn.csc_eq]
    field_simp
    linear_combination -h2
  simp only [sub_eq_add_neg n 2, L.dom_sub_ofNat, L.pow_sub_ofNat s0]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (e + f * x) m = p at *
  generalize P.pow (I.fn .csc (c + d * x)) n = q at *
  generalize I.fn .csc (c + d * x) = σ at *
  generalize I.cos (c + d * x) = s at *
  have h3 : b ^ 2 * (σ ^ 2)⁻¹ = b ^ 2 - b ^ 2 * s ^ 2 := by
    field_simp
    linear_combination (-(b ^ 2)) * h1
  field_simp
  linear_combination (b ^ 2 * p * q) * h1

theorem rule20_fractional_real : rule20.HoldsF .real :=
  rule20_linear Laws.real

theorem rule20_fractional_complex : rule20.HoldsF .complex :=
  rule20_linear Laws.complex

theorem rule22_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule22_nondegenerate.conditions rule22_nondegenerate.body rule22_nondegenerate.result
      rule22_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule22_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨hm, hs, hn⟩, hu⟩ := hF
  have C0 := L.fn.sec_ne _ hs
  have s0 := L.pow.ne_zero _ _ hn
  simp only [sub_eq_add_neg n 1, L.dom_sub_one, L.pow_sub_one s0]
  rw [show (I.fn .sec (c + d * x))⁻¹ = I.cos (c + d * x) by rw [L.fn.sec_eq, inv_inv]]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (e + f * x) m = p at *
  generalize P.pow (I.fn .sec (c + d * x)) n = q at *
  generalize I.cos (c + d * x) = s at *
  have a0 : a ≠ 0 := by tauto
  field_simp
  ring

theorem rule22_nondegenerate_fractional_real : rule22_nondegenerate.HoldsF .real :=
  rule22_nondegenerate_linear Laws.real

theorem rule22_nondegenerate_fractional_complex : rule22_nondegenerate.HoldsF .complex :=
  rule22_nondegenerate_linear Laws.complex

theorem rule32_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule32_nondegenerate.conditions rule32_nondegenerate.body rule32_nondegenerate.result
      rule32_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule32_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨⟨hm, hp⟩, hs, hn⟩, hu⟩ := hF
  have C0 := L.fn.sec_ne _ hs
  have s0 := L.pow.ne_zero _ _ hn
  simp only [sub_eq_add_neg n 1, L.dom_sub_one, L.pow_sub_one s0]
  rw [show (I.fn .sec (c + d * x))⁻¹ = I.cos (c + d * x) by rw [L.fn.sec_eq, inv_inv]]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.sin (c + d * x)) p = v at *
  generalize P.pow (e + f * x) m = p at *
  generalize P.pow (I.fn .sec (c + d * x)) n = q at *
  generalize I.cos (c + d * x) = s at *
  have a0 : a ≠ 0 := by tauto
  field_simp
  ring

theorem rule32_nondegenerate_fractional_real : rule32_nondegenerate.HoldsF .real :=
  rule32_nondegenerate_linear Laws.real

theorem rule32_nondegenerate_fractional_complex : rule32_nondegenerate.HoldsF .complex :=
  rule32_nondegenerate_linear Laws.complex

theorem rule71_source_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule71_source.conditions rule71_source.body rule71_source.result
      rule71_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule71_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  have h1 : I.cos (2 * c + 2 * d * x) = 1 - 2 * I.sin (c + d * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h2 := L.fn.sq (c + d * x)
  obtain ⟨-, -, -, ⟨n, rfl⟩, -⟩ := hc
  simp only [L.dom_int, L.pow_int] at hF ⊢
  have h3 : 2 * a + b - b * I.cos (2 * c + 2 * d * x) = 2 * (a + b * I.sin (c + d * x) ^ 2) := by
    rw [h1]
    linear_combination 0 * h2
  rw [h3, mul_zpow]
  have h4 := zpow_ne_zero n (two_ne_zero (α := 𝕜))
  refine ⟨⟨hF.1, mul_ne_zero two_ne_zero hF.2⟩, ⟨two_ne_zero, h4⟩, ?_⟩
  field_simp

theorem rule71_source_fractional_real : rule71_source.HoldsF .real :=
  rule71_source_linear Laws.real

theorem rule71_source_fractional_complex : rule71_source.HoldsF .complex :=
  rule71_source_linear Laws.complex

theorem rule72_source_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule72_source.conditions rule72_source.body rule72_source.result
      rule72_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule72_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  have h1 : I.cos (2 * c + 2 * d * x) = 1 - 2 * I.sin (c + d * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h2 := L.fn.sq (c + d * x)
  obtain ⟨-, -, -, ⟨n, rfl⟩, -⟩ := hc
  simp only [L.dom_int, L.pow_int] at hF ⊢
  have h3 : 2 * a + b + b * I.cos (2 * c + 2 * d * x) = 2 * (a + b * I.cos (c + d * x) ^ 2) := by
    rw [h1]
    linear_combination (-2 * b) * h2
  rw [h3, mul_zpow]
  have h4 := zpow_ne_zero n (two_ne_zero (α := 𝕜))
  refine ⟨⟨hF.1, mul_ne_zero two_ne_zero hF.2⟩, ⟨two_ne_zero, h4⟩, ?_⟩
  field_simp

theorem rule72_source_fractional_real : rule72_source.HoldsF .real :=
  rule72_source_linear Laws.real

theorem rule72_source_fractional_complex : rule72_source.HoldsF .complex :=
  rule72_source_linear Laws.complex

theorem rule74_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule74.conditions rule74.body rule74.result
      rule74.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule74, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "b" = b, env "c" = c at *
  have h1 : I.cos (2 * d + 2 * e * x) = 1 - 2 * I.sin (d + e * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h2 := L.fn.sq (d + e * x)
  obtain ⟨⟨hm, hs⟩, hF⟩ := hF
  have C0 := L.fn.sec_ne _ hs
  simp only [L.fn.sec_eq, L.fn.tan_eq] at hF ⊢
  have h3 : b + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) ^ 2 = (b + c + (b - c) * I.cos (2 * d + 2 * e * x)) * 2⁻¹ * ((I.cos (d + e * x))⁻¹) ^ 2 := by
    rw [h1]
    field_simp
    linear_combination (2 * b) * h2
  rw [h3] at hF ⊢
  have h4 : b + c + (b - c) * I.cos (2 * d + 2 * e * x) ≠ 0 := by
    intro h
    simp [h] at hF
  generalize b + c + (b - c) * I.cos (2 * d + 2 * e * x) = u at *
  refine ⟨⟨hm, h4⟩, ?_⟩
  generalize I.cos (d + e * x) = t at *
  field_simp

theorem rule74_fractional_real : rule74.HoldsF .real :=
  rule74_linear Laws.real

theorem rule74_fractional_complex : rule74.HoldsF .complex :=
  rule74_linear Laws.complex

theorem rule75_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule75.conditions rule75.body rule75.result
      rule75.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule75, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "b" = b, env "a" = a, env "c" = c at *
  have h1 : I.cos (2 * d + 2 * e * x) = 1 - 2 * I.sin (d + e * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h2 := L.fn.sq (d + e * x)
  obtain ⟨⟨hm, hs⟩, hF⟩ := hF
  have C0 := L.fn.sec_ne _ hs
  simp only [L.fn.sec_eq, L.fn.tan_eq] at hF ⊢
  have h3 : b + a * (I.cos (d + e * x))⁻¹ ^ 2 + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) ^ 2 = (2 * a + b + c + (b - c) * I.cos (2 * d + 2 * e * x)) * 2⁻¹ * ((I.cos (d + e * x))⁻¹) ^ 2 := by
    rw [h1]
    field_simp
    linear_combination (2 * b) * h2
  rw [h3] at hF ⊢
  have h4 : 2 * a + b + c + (b - c) * I.cos (2 * d + 2 * e * x) ≠ 0 := by
    intro h
    simp [h] at hF
  generalize 2 * a + b + c + (b - c) * I.cos (2 * d + 2 * e * x) = u at *
  refine ⟨⟨hm, h4⟩, ?_⟩
  generalize I.cos (d + e * x) = t at *
  field_simp

theorem rule75_fractional_real : rule75.HoldsF .real :=
  rule75_linear Laws.real

theorem rule75_fractional_complex : rule75.HoldsF .complex :=
  rule75_linear Laws.complex

theorem rule76_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule76.conditions rule76.body rule76.result
      rule76.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule76, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "c" = c, env "b" = b at *
  have h1 : I.cos (2 * d + 2 * e * x) = 1 - 2 * I.sin (d + e * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h2 := L.fn.sq (d + e * x)
  obtain ⟨⟨hm, hs⟩, hF⟩ := hF
  have C0 := L.fn.csc_ne _ hs
  simp only [L.fn.csc_eq, L.fn.cot_eq] at hF ⊢
  have h3 : c + b * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) ^ 2 = (b + c + (b - c) * I.cos (2 * d + 2 * e * x)) * 2⁻¹ * ((I.sin (d + e * x))⁻¹) ^ 2 := by
    rw [h1]
    field_simp
    linear_combination (2 * b) * h2
  rw [h3] at hF ⊢
  have h4 : b + c + (b - c) * I.cos (2 * d + 2 * e * x) ≠ 0 := by
    intro h
    simp [h] at hF
  generalize b + c + (b - c) * I.cos (2 * d + 2 * e * x) = u at *
  refine ⟨⟨hm, h4⟩, ?_⟩
  generalize I.sin (d + e * x) = t at *
  field_simp

theorem rule76_fractional_real : rule76.HoldsF .real :=
  rule76_linear Laws.real

theorem rule76_fractional_complex : rule76.HoldsF .complex :=
  rule76_linear Laws.complex

theorem rule77_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule77.conditions rule77.body rule77.result
      rule77.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule77, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "c" = c, env "b" = b, env "a" = a at *
  have h1 : I.cos (2 * d + 2 * e * x) = 1 - 2 * I.sin (d + e * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h2 := L.fn.sq (d + e * x)
  obtain ⟨⟨hm, hs⟩, hF⟩ := hF
  have C0 := L.fn.csc_ne _ hs
  simp only [L.fn.csc_eq, L.fn.cot_eq] at hF ⊢
  have h3 : c + b * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) ^ 2 + a * (I.sin (d + e * x))⁻¹ ^ 2 = (2 * a + b + c + (b - c) * I.cos (2 * d + 2 * e * x)) * 2⁻¹ * ((I.sin (d + e * x))⁻¹) ^ 2 := by
    rw [h1]
    field_simp
    linear_combination (2 * b) * h2
  rw [h3] at hF ⊢
  have h4 : 2 * a + b + c + (b - c) * I.cos (2 * d + 2 * e * x) ≠ 0 := by
    intro h
    simp [h] at hF
  generalize 2 * a + b + c + (b - c) * I.cos (2 * d + 2 * e * x) = u at *
  refine ⟨⟨hm, h4⟩, ?_⟩
  generalize I.sin (d + e * x) = t at *
  field_simp

theorem rule77_fractional_real : rule77.HoldsF .real :=
  rule77_linear Laws.real

theorem rule77_fractional_complex : rule77.HoldsF .complex :=
  rule77_linear Laws.complex

end OSR.Rubi.S4_7_9
