module

public import OSR.Rubi.C4.S4_7_4.Proofs1
public import OSR.Rubi.C4.S4_7_4.Proofs2
public import OSR.Rubi.C4.S4_7_4.Stated
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.7.4: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_7_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule32_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule32.conditions rule32.body rule32.result
      rule32.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule32, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "g" = g, env "c" = c, env "d" = d, env "p" = p at *
  obtain ⟨h1, h2, -⟩ := hc
  have b0 : b ≠ 0 := by
    rintro rfl
    simp at h2
  obtain rfl : d = 2 * b := by
    field_simp at h2
    linear_combination h2.2
  obtain rfl : c = 2 * a := by
    refine mul_left_cancel₀ b0 ?_
    linear_combination h1
  have h3 : I.cos (2 * a + 2 * b * x) = 1 - 2 * I.sin (a + b * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h4 := L.fn.sq (a + b * x)
  have h5 := L.fn.half
  refine ⟨by tauto, ?_⟩
  rw [h3]
  generalize P.pow (g * I.sin (2 * a + 2 * b * x)) p = u at *
  generalize I.sin (a + b * x) = s at *
  generalize I.cos (a + b * x) = t at *
  field_simp
  linear_combination (-4 * s ^ 2 * u) * h4

theorem rule32_fractional_real : rule32.HoldsF .real :=
  rule32_linear Laws.real

theorem rule32_fractional_complex : rule32.HoldsF .complex :=
  rule32_linear Laws.complex

theorem rule4_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result
      rule4.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "g" = g, env "c" = c, env "d" = d, env "p" = p at *
  obtain ⟨h1, h2, -⟩ := hc
  have b0 : b ≠ 0 := by
    rintro rfl
    simp at h2
  obtain rfl : d = 2 * b := by
    field_simp at h2
    linear_combination h2.2
  obtain rfl : c = 2 * a := by
    refine mul_left_cancel₀ b0 ?_
    linear_combination h1
  have h3 : I.cos (2 * a + 2 * b * x) = 1 - 2 * I.sin (a + b * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h4 := L.fn.sq (a + b * x)
  have h5 := L.fn.half
  refine ⟨by tauto, ?_⟩
  rw [h3]
  generalize P.pow (g * I.sin (2 * a + 2 * b * x)) p = u at *
  generalize I.sin (a + b * x) = s at *
  generalize I.cos (a + b * x) = t at *
  field_simp
  linear_combination (-2 * u) * h4

theorem rule4_fractional_real : rule4.HoldsF .real :=
  rule4_linear Laws.real

theorem rule4_fractional_complex : rule4.HoldsF .complex :=
  rule4_linear Laws.complex

theorem rule5_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result
      rule5.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule5, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "g" = g, env "c" = c, env "d" = d, env "p" = p at *
  obtain ⟨h1, h2, -⟩ := hc
  have b0 : b ≠ 0 := by
    rintro rfl
    simp at h2
  obtain rfl : d = 2 * b := by
    field_simp at h2
    linear_combination h2.2
  obtain rfl : c = 2 * a := by
    refine mul_left_cancel₀ b0 ?_
    linear_combination h1
  have h3 : I.cos (2 * a + 2 * b * x) = 1 - 2 * I.sin (a + b * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h4 := L.fn.sq (a + b * x)
  have h5 := L.fn.half
  refine ⟨by tauto, ?_⟩
  rw [h3]
  generalize P.pow (g * I.sin (2 * a + 2 * b * x)) p = u at *
  generalize I.sin (a + b * x) = s at *
  generalize I.cos (a + b * x) = t at *
  field_simp
  ring

theorem rule5_fractional_real : rule5.HoldsF .real :=
  rule5_linear Laws.real

theorem rule5_fractional_complex : rule5.HoldsF .complex :=
  rule5_linear Laws.complex

end OSR.Rubi.S4_7_4
