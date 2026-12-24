module

public import OSR.Rubi.C4.S4_3_7.Proofs
public import OSR.Rubi.C4.S4_3_7.Stated
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.3.7: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_3_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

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
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨n, rfl⟩, ⟨p, rfl⟩, d0, -⟩ := hc
  obtain ⟨hR, hu⟩ := hF
  have e1 : (n : 𝕜) * p = ((n * p : ℤ) : 𝕜) := by push_cast; ring
  have R0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hR.2)
  have h0 := L.pow.ne_zero _ _ hR.2
  simp only [e1, sub_eq_add_neg, L.dom_sub, L.pow_sub h0, L.dom_int, L.pow_int] at hu ⊢
  have S0 := L.fn.cot_ne _ hR.1
  have h1 : I.fn .cot (e + f * x) * I.tan (e + f * x) = 1 := by
    rw [L.fn.cot_eq] at R0
    have C0 := left_ne_zero_of_mul R0
    rw [L.fn.cot_eq, L.fn.tan_eq]
    field_simp
  have h2 : a + b * I.tan (e + f * x) ^ n = (b + a * I.fn .cot (e + f * x) ^ n) * I.tan (e + f * x) ^ n := by
    have h3 : I.fn .cot (e + f * x) ^ n * I.tan (e + f * x) ^ n = 1 := by rw [← mul_zpow, h1, one_zpow]
    linear_combination -a * h3
  rw [h2] at hu ⊢
  replace hu := hu.2
  have h4 := left_ne_zero_of_mul hu
  have h5 : (d * I.fn .cot (e + f * x)) ^ (n * p) * (I.tan (e + f * x) ^ n) ^ p = d ^ (n * p) := by
    rw [← zpow_mul, ← mul_zpow, mul_assoc, h1, mul_one]
  have h6 := zpow_ne_zero (n * p) h0
  have h7 := zpow_ne_zero (n * p) d0
  refine ⟨⟨hR, ⟨hR.1, R0⟩, h4⟩, d0, ?_⟩
  rw [mul_zpow (b + a * _), ← h5]
  field_simp

theorem rule17_fractional_real : rule17.HoldsF .real :=
  rule17_linear Laws.real

theorem rule17_fractional_complex : rule17.HoldsF .complex :=
  rule17_linear Laws.complex

theorem rule4_source_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule4_source.conditions rule4_source.body rule4_source.result
      rule4_source.integrals := by
  refine L.reduction (derivative% rule4_source) rfl (by decide) fun env hc x hF => ?_
  simp only [rule4_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨hT, hu⟩ := hF
  have C0 := L.fn.tan_ne _ hT
  have h1 := L.fn.sq (e + f * x)
  have h2 : I.fn .sec (e + f * x) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    rw [L.fn.sec_eq, L.fn.tan_eq]
    field_simp
    linear_combination -h1
  have h3 : a - b ≠ 0 := sub_ne_zero.2 hc
  rw [h2]
  refine ⟨⟨L.fn.sec_of _ C0, hT, hu⟩, by tauto, ?_⟩
  generalize I.tan (e + f * x) = τ at *
  field_simp
  ring

theorem rule4_source_fractional_real : rule4_source.HoldsF .real :=
  rule4_source_reduction Laws.real

theorem rule4_source_fractional_complex : rule4_source.HoldsF .complex :=
  rule4_source_reduction Laws.complex

end OSR.Rubi.S4_3_7
