module

public import OSR.Rubi.C4.S4_5_1_4.Proofs
public import OSR.Rubi.C4.S4_5_1_4.Stated
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.5.1.4: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_5_1_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule12_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule12_nondegenerate.conditions rule12_nondegenerate.body rule12_nondegenerate.result
      rule12_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule12_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨-, a0⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  have S0 := L.fn.csc_ne _ h3
  simp only [L.fn.csc_eq] at h4 ⊢
  have h6 : a + b * (I.sin (c + d * x))⁻¹ =
      (b + a * I.sin (c + d * x)) * (I.sin (c + d * x))⁻¹ := by
    field_simp
    ring
  rw [h6] at h4 ⊢
  have h5 := left_ne_zero_of_mul h4
  generalize I.root (e * I.fn .cot (c + d * x)) 2 = r at *
  generalize I.sin (c + d * x) = s at *
  refine ⟨by tauto, by tauto, ?_⟩
  field_simp
  ring

theorem rule12_nondegenerate_fractional_real : rule12_nondegenerate.HoldsF .real :=
  rule12_nondegenerate_linear Laws.real

theorem rule12_nondegenerate_fractional_complex : rule12_nondegenerate.HoldsF .complex :=
  rule12_nondegenerate_linear Laws.complex

theorem rule17_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result
      rule17.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule17, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨-, ⟨k, hk⟩, -⟩ := hc
  obtain rfl : m = 2 * k := by linear_combination 2 * hk
  have e1 : (2 : 𝕜) * k * 2⁻¹ = k := by field_simp
  obtain ⟨⟨h1, hm⟩, h2, hu⟩ := hF
  have S0 := L.fn.csc_ne _ h2
  have h3 : -1 + I.fn .csc (c + d * x) ^ 2 = I.fn .cot (c + d * x) ^ 2 := by
    have h4 := L.fn.sq (c + d * x)
    rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    linear_combination -h4
  simp only [e1, h3, L.dom_two_mul_int, L.dom_int, L.pow_two_mul_int, L.pow_int] at hm ⊢
  refine ⟨⟨⟨h2, hu⟩, h2, pow_ne_zero 2 hm⟩, ?_⟩
  rw [pow_two, pow_two, mul_zpow]
  ring

theorem rule17_fractional_complex : rule17.HoldsF .complex :=
  rule17_linear Laws.complex

theorem rule18_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result
      rule18.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule18, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨-, -, -, -, hm⟩ := hc
  obtain rfl : m = ((-2 : ℤ) : 𝕜) := by rw [hm]; push_cast; ring
  have e1 : -(((-2 : ℤ) : 𝕜) * 2⁻¹) = ((1 : ℤ) : 𝕜) := by push_cast; linear_combination L.fn.half
  obtain ⟨⟨h1, hm⟩, h2, hu⟩ := hF
  have S0 := L.fn.csc_ne _ h2
  simp only [L.dom_int, L.pow_int] at hm
  have C0 : I.cos (c + d * x) ≠ 0 := by
    rw [L.fn.cot_eq] at hm
    exact left_ne_zero_of_mul hm
  have h3 : -1 + I.fn .sec (c + d * x) ^ 2 = (I.fn .cot (c + d * x) ^ 2)⁻¹ := by
    have h4 := L.fn.sq (c + d * x)
    rw [L.fn.sec_eq, L.fn.cot_eq]
    field_simp
    linear_combination -h4
  simp only [e1, h3, L.dom_int, L.pow_int]
  refine ⟨⟨⟨h2, hu⟩, L.fn.sec_of _ C0, inv_ne_zero (pow_ne_zero 2 hm)⟩, ?_⟩
  rw [zpow_one, zpow_neg, zpow_ofNat, mul_comm]

theorem rule18_fractional_complex : rule18.HoldsF .complex :=
  rule18_linear Laws.complex

theorem rule20_source_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule20_source.conditions rule20_source.body rule20_source.result
      rule20_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule20_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨-, ⟨n, rfl⟩, ⟨m, rfl⟩, -⟩ := hc
  simp only [← Int.cast_add, L.dom_int, L.pow_int, L.fn.csc_eq, L.fn.cot_eq] at hF ⊢
  obtain ⟨⟨h1, hm⟩, h3, hu⟩ := hF
  have S0 := L.fn.csc_ne _ h3
  have h2 : a + b * (I.sin (c + d * x))⁻¹ =
      (b + a * I.sin (c + d * x)) * (I.sin (c + d * x))⁻¹ := by
    field_simp
    ring
  rw [h2] at hu ⊢
  simp only [mul_zpow, inv_zpow, zpow_add₀ S0]
  have s1 := zpow_ne_zero m S0
  have s2 := zpow_ne_zero n S0
  refine ⟨⟨⟨left_ne_zero_of_mul hm, left_ne_zero_of_mul hu⟩, S0, mul_ne_zero s1 s2⟩, ?_⟩
  field_simp

theorem rule20_source_fractional_real : rule20_source.HoldsF .real :=
  rule20_source_linear Laws.real

theorem rule20_source_fractional_complex : rule20_source.HoldsF .complex :=
  rule20_source_linear Laws.complex

theorem rule5_source_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule5_source.conditions rule5_source.body rule5_source.result
      rule5_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule5_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [L.fn.csc_eq, L.fn.cot_eq] at hF ⊢
  obtain ⟨h1, h3, h4⟩ := hF
  have S0 := L.fn.csc_ne _ h1
  have C0 := left_ne_zero_of_mul h4
  refine ⟨C0, ?_⟩
  field_simp
  ring

theorem rule5_source_fractional_real : rule5_source.HoldsF .real :=
  rule5_source_linear Laws.real

theorem rule5_source_fractional_complex : rule5_source.HoldsF .complex :=
  rule5_source_linear Laws.complex

end OSR.Rubi.S4_5_1_4
