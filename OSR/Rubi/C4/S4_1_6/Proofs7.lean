module

public import OSR.Rubi.C4.S4_1_6.Proofs2
public import OSR.Rubi.C4.S4_1_6.Proofs3
public import OSR.Rubi.C4.S4_1_6.Stated
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.1.6: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_1_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule50_source_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule50_source.conditions rule50_source.body rule50_source.result
      rule50_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule50_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "c" = c at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have C0 := L.fn.tan_ne _ h2
  simp only [L.fn.sec_eq, L.fn.tan_eq] at h3 ⊢
  have h4 : a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) =
      (b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) * (I.cos (d + e * x))⁻¹ := by
    field_simp
    ring
  rw [h4] at h3 ⊢
  have h5 := left_ne_zero_of_mul h3
  exact ⟨h5, by field_simp⟩

theorem rule50_source_fractional_real : rule50_source.HoldsF .real :=
  rule50_source_linear Laws.real

theorem rule50_source_fractional_complex : rule50_source.HoldsF .complex :=
  rule50_source_linear Laws.complex

theorem rule51_source_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule51_source.conditions rule51_source.body rule51_source.result
      rule51_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule51_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "c" = c at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have C0 := L.fn.cot_ne _ h2
  simp only [L.fn.csc_eq, L.fn.cot_eq] at h3 ⊢
  have h4 : a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) =
      (b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) * (I.sin (d + e * x))⁻¹ := by
    field_simp
    ring
  rw [h4] at h3 ⊢
  have h5 := left_ne_zero_of_mul h3
  exact ⟨h5, by field_simp⟩

theorem rule51_source_fractional_real : rule51_source.HoldsF .real :=
  rule51_source_linear Laws.real

theorem rule51_source_fractional_complex : rule51_source.HoldsF .complex :=
  rule51_source_linear Laws.complex

theorem rule52_source_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule52_source.conditions rule52_source.body rule52_source.result
      rule52_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule52_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨k, rfl⟩ := hc
  simp only [L.dom_int, L.pow_int] at hF ⊢
  obtain ⟨-, ⟨h1, h2⟩, h3⟩ := hF
  have C0 := L.fn.tan_ne _ h2
  simp only [L.fn.sec_eq, L.fn.tan_eq] at h3 ⊢
  have h4 : a + b * (I.cos (d + e * x))⁻¹ + c * (I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) =
      (b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) * (I.cos (d + e * x))⁻¹ := by
    field_simp
    ring
  rw [h4] at h3 ⊢
  rw [mul_zpow, inv_zpow]
  have h6 := zpow_ne_zero k C0
  exact ⟨left_ne_zero_of_mul h3, by field_simp⟩

theorem rule52_source_fractional_real : rule52_source.HoldsF .real :=
  rule52_source_linear Laws.real

theorem rule52_source_fractional_complex : rule52_source.HoldsF .complex :=
  rule52_source_linear Laws.complex

theorem rule53_source_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule53_source.conditions rule53_source.body rule53_source.result
      rule53_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule53_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨k, rfl⟩ := hc
  simp only [L.dom_int, L.pow_int] at hF ⊢
  obtain ⟨-, ⟨h1, h2⟩, h3⟩ := hF
  have C0 := L.fn.cot_ne _ h2
  simp only [L.fn.csc_eq, L.fn.cot_eq] at h3 ⊢
  have h4 : a + b * (I.sin (d + e * x))⁻¹ + c * (I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) =
      (b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) * (I.sin (d + e * x))⁻¹ := by
    field_simp
    ring
  rw [h4] at h3 ⊢
  rw [mul_zpow, inv_zpow]
  have h6 := zpow_ne_zero k C0
  exact ⟨left_ne_zero_of_mul h3, by field_simp⟩

theorem rule53_source_fractional_real : rule53_source.HoldsF .real :=
  rule53_source_linear Laws.real

theorem rule53_source_fractional_complex : rule53_source.HoldsF .complex :=
  rule53_source_linear Laws.complex

end OSR.Rubi.S4_1_6
