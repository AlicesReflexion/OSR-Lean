module

public import OSR.Rubi.C4.S4_7_7.Stated
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.7.7: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_7_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule34_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule34.conditions rule34.body rule34.result
      rule34.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule34, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨hfg, ⟨m, rfl⟩, ⟨n, rfl⟩, hmn, -⟩ := hc
  obtain rfl : n = -m := by
    have h : ((m + n : ℤ) : 𝕜) = ((0 : ℤ) : 𝕜) := by push_cast; simpa using hmn
    have := Int.cast_injective h
    omega
  obtain rfl : f = g := by linear_combination hfg
  simp only [Int.cast_neg, L.dom_int, L.dom_neg_int, L.pow_int, L.pow_neg_int] at hF ⊢
  obtain ⟨⟨hF1, hs⟩, hu⟩ := hF
  have h1 : I.sin (d + e * x) = 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) * I.cos (d * 2⁻¹ + e * x * 2⁻¹) := by
    rw [← L.fn.sin_two]
    congr 1
    field_simp
  have h2 : I.cos (d + e * x) = 1 - 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    field_simp
  have h3 := L.fn.sq (d * 2⁻¹ + e * x * 2⁻¹)
  rw [h1] at hs ⊢
  rw [h2] at hu ⊢
  have S0 := right_ne_zero_of_mul (left_ne_zero_of_mul hs)
  have C0 := right_ne_zero_of_mul hs
  have T0 : I.tan (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    rw [L.fn.tan_eq]
    exact mul_ne_zero S0 (inv_ne_zero C0)
  have h4 : f + f * (1 - 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) =
      2 * f * I.cos (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by linear_combination (-2 * f) * h3
  rw [h4] at hu ⊢
  have f0 := right_ne_zero_of_mul (left_ne_zero_of_mul hu)
  refine ⟨⟨hF1, L.fn.tan_of _ C0, T0⟩, f0, ?_⟩
  have h5 : 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) * I.cos (d * 2⁻¹ + e * x * 2⁻¹) *
      (2 * f * I.cos (d * 2⁻¹ + e * x * 2⁻¹) ^ 2)⁻¹ = I.sin (d * 2⁻¹ + e * x * 2⁻¹) * (I.cos (d * 2⁻¹ + e * x * 2⁻¹))⁻¹ * f⁻¹ := by
    generalize I.sin (d * 2⁻¹ + e * x * 2⁻¹) = s at *
    generalize I.cos (d * 2⁻¹ + e * x * 2⁻¹) = t at *
    field_simp
  have h6 := congrArg (· ^ m) h5
  rw [L.fn.tan_eq]
  simp only [mul_zpow, inv_zpow] at h6 ⊢
  linear_combination (-(P.pow F (c * (a + b * x)))) * h6

theorem rule34_fractional_real : rule34.HoldsF .real :=
  rule34_linear Laws.real

theorem rule34_fractional_complex : rule34.HoldsF .complex :=
  rule34_linear Laws.complex

theorem rule35_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule35.conditions rule35.body rule35.result
      rule35.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule35, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨hfg, ⟨m, rfl⟩, ⟨n, rfl⟩, hmn, -⟩ := hc
  obtain rfl : n = -m := by
    have h : ((m + n : ℤ) : 𝕜) = ((0 : ℤ) : 𝕜) := by push_cast; simpa using hmn
    have := Int.cast_injective h
    omega
  obtain rfl : g = -f := by linear_combination hfg
  simp only [Int.cast_neg, L.dom_int, L.dom_neg_int, L.pow_int, L.pow_neg_int] at hF ⊢
  obtain ⟨⟨hF1, hs⟩, hu⟩ := hF
  have h1 : I.sin (d + e * x) = 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) * I.cos (d * 2⁻¹ + e * x * 2⁻¹) := by
    rw [← L.fn.sin_two]
    congr 1
    field_simp
  have h2 : I.cos (d + e * x) = 1 - 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    field_simp
  have h3 := L.fn.sq (d * 2⁻¹ + e * x * 2⁻¹)
  rw [h1] at hs ⊢
  rw [h2] at hu ⊢
  have S0 := right_ne_zero_of_mul (left_ne_zero_of_mul hs)
  have C0 := right_ne_zero_of_mul hs
  have T0 : I.fn .cot (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    rw [L.fn.cot_eq]
    exact mul_ne_zero C0 (inv_ne_zero S0)
  have h4 : f - f * (1 - 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) =
      2 * f * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by ring
  simp only [neg_mul, ← sub_eq_add_neg] at hu ⊢
  rw [h4] at hu ⊢
  have f0 := right_ne_zero_of_mul (left_ne_zero_of_mul hu)
  refine ⟨⟨hF1, L.fn.cot_of _ S0, T0⟩, f0, ?_⟩
  have h5 : 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) * I.cos (d * 2⁻¹ + e * x * 2⁻¹) *
      (2 * f * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2)⁻¹ = I.cos (d * 2⁻¹ + e * x * 2⁻¹) * (I.sin (d * 2⁻¹ + e * x * 2⁻¹))⁻¹ * f⁻¹ := by
    generalize I.sin (d * 2⁻¹ + e * x * 2⁻¹) = s at *
    generalize I.cos (d * 2⁻¹ + e * x * 2⁻¹) = t at *
    field_simp
  have h6 := congrArg (· ^ m) h5
  rw [L.fn.cot_eq]
  simp only [mul_zpow, inv_zpow] at h6 ⊢
  linear_combination (-(P.pow F (c * (a + b * x)))) * h6

theorem rule35_fractional_real : rule35.HoldsF .real :=
  rule35_linear Laws.real

theorem rule35_fractional_complex : rule35.HoldsF .complex :=
  rule35_linear Laws.complex

end OSR.Rubi.S4_7_7
