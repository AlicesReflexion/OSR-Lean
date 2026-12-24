module

public import OSR.Rubi.C4.S4_5_4_1.Proofs1
public import OSR.Rubi.C4.S4_5_4_1.Stated
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.5.4.1: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_5_4_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule10_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule10_nondegenerate.conditions rule10_nondegenerate.body rule10_nondegenerate.result
      rule10_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule10_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "f" = f, env "C" = C, env "a" = a, env "b" = b at *
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  field_simp
  ring1

theorem rule10_nondegenerate_fractional_real : rule10_nondegenerate.HoldsF .real :=
  rule10_nondegenerate_linear Laws.real

theorem rule10_nondegenerate_fractional_complex : rule10_nondegenerate.HoldsF .complex :=
  rule10_nondegenerate_linear Laws.complex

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
  generalize env "A" = A, env "B" = B, env "e" = e, env "f" = f, env "C" = C, env "a" = a, env "b" = b at *
  refine ⟨by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * σ) (by assumption)
  generalize I.root (a + b * σ) 2 = r1 at *
  ring1

theorem rule18_fractional_real : rule18.HoldsF .real :=
  rule18_linear Laws.real

theorem rule18_fractional_complex : rule18.HoldsF .complex :=
  rule18_linear Laws.complex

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
  generalize env "A" = A, env "C" = C, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  refine ⟨by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * σ) (by assumption)
  generalize I.root (a + b * σ) 2 = r1 at *
  ring1

theorem rule19_fractional_real : rule19.HoldsF .real :=
  rule19_linear Laws.real

theorem rule19_fractional_complex : rule19.HoldsF .complex :=
  rule19_linear Laws.complex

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
  generalize env "e" = e, env "f" = f, env "m" = m, env "A" = A, env "C" = C at *
  obtain ⟨-, ⟨k, hk⟩, -⟩ := hc
  obtain rfl : m = ((2 * k - 1 : ℤ) : 𝕜) := by
    push_cast
    linear_combination 2 * hk - (m + 1) * L.fn.half
  obtain ⟨h1, -⟩ := hF
  have S0 := L.fn.csc_ne _ h1.1
  have h2 : ((2 * k - 1 : ℤ) : 𝕜) + 2 = ((2 * k - 1 + 2 : ℤ) : 𝕜) := by push_cast; ring
  have h3 := zpow_ne_zero (2 * k - 1) S0
  simp only [h2, L.dom_int, L.pow_int, L.fn.csc_eq, inv_zpow, zpow_add₀ S0, zpow_ofNat]
  refine ⟨⟨S0, mul_ne_zero h3 (pow_ne_zero 2 S0)⟩, ?_⟩
  generalize I.sin (e + f * x) ^ (2 * k - 1) = u at *
  field_simp
  ring

theorem rule4_fractional_real : rule4.HoldsF .real :=
  rule4_linear Laws.real

theorem rule4_fractional_complex : rule4.HoldsF .complex :=
  rule4_linear Laws.complex

theorem rule8_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule8_nondegenerate.conditions rule8_nondegenerate.body rule8_nondegenerate.result
      rule8_nondegenerate.integrals := by
  refine L.reduction (derivative% rule8_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule8_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "A" = A, env "B" = B, env "C" = C at *
  have hs : I.fnDefined .csc (e + f * x) := by tauto
  have ht := L.fn.cot_of _ (L.fn.csc_ne _ hs)
  have f1 := FnDeriv.csc L.fn hs rfl
  have f2 := FnDeriv.cot L.fn ht rfl
  have h1 : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    have h2 := L.fn.sq (e + f * x)
    have S0 := L.fn.csc_ne _ hs
    rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    linear_combination -h2
  refine ⟨⟨hs, hs⟩, ⟨⟨⟨hs, ht⟩, hc⟩, fun _ => f1, fun _ => f2⟩, ?_⟩
  clear f1 f2
  generalize I.fn .csc (e + f * x) = σ at *
  generalize I.fn .cot (e + f * x) = τ at *
  field_simp
  linear_combination (-2 * b * C * σ) * h1

theorem rule8_nondegenerate_fractional_real : rule8_nondegenerate.HoldsF .real :=
  rule8_nondegenerate_reduction Laws.real

theorem rule8_nondegenerate_fractional_complex : rule8_nondegenerate.HoldsF .complex :=
  rule8_nondegenerate_reduction Laws.complex

theorem rule9_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule9_nondegenerate.conditions rule9_nondegenerate.body rule9_nondegenerate.result
      rule9_nondegenerate.integrals := by
  refine L.reduction (derivative% rule9_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule9_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "A" = A, env "C" = C at *
  have hs : I.fnDefined .csc (e + f * x) := by tauto
  have ht := L.fn.cot_of _ (L.fn.csc_ne _ hs)
  have f1 := FnDeriv.csc L.fn hs rfl
  have f2 := FnDeriv.cot L.fn ht rfl
  have h1 : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    have h2 := L.fn.sq (e + f * x)
    have S0 := L.fn.csc_ne _ hs
    rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    linear_combination -h2
  refine ⟨⟨hs, hs⟩, ⟨⟨⟨hs, ht⟩, hc⟩, fun _ => f1, fun _ => f2⟩, ?_⟩
  clear f1 f2
  generalize I.fn .csc (e + f * x) = σ at *
  generalize I.fn .cot (e + f * x) = τ at *
  field_simp
  linear_combination (-2 * b * C * σ) * h1

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real :=
  rule9_nondegenerate_reduction Laws.real

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF .complex :=
  rule9_nondegenerate_reduction Laws.complex

end OSR.Rubi.S4_5_4_1
