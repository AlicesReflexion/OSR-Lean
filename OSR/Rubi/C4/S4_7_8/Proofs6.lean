module

public import OSR.Rubi.C4.S4_7_8.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.7.8: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi.S4_7_8

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule15_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  refine L.reduction (derivative% rule15) rfl (by decide) fun env hc x hF => ?_
  simp only [rule15, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hp4 := L.int_pow (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜)) (r := I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (rfl)
  have hz1 : I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ (k1 - 1) = I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.sin (d * (a + b * I.ln (c * P.pow x n))))⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1 * 1) (r := I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.sin (d * (a + b * I.ln (c * P.pow x n))))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz1)
  have hp6 := L.int_pow (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1) (r := I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.sin (d * (a + b * I.ln (c * P.pow x n))))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz1)
  have hz2 : I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ (k1 - 2) = I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.int_pow (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1 * 1 + -1) (r := I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz2)
  have hp8 := L.int_pow (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1 * 2) (r := I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz2)
  simp only [hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, and_true]
  have hn1 : b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + m ^ 2 + 2 * m + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : b ^ 2 * d ^ 2 * e * n ^ 2 * (k1 : 𝕜) ^ 2 + e * (m + 1) ^ 2 ≠ 0 := by
    rw [show b ^ 2 * d ^ 2 * e * n ^ 2 * (k1 : 𝕜) ^ 2 + e * (m + 1) ^ 2 = e * (b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + m ^ 2 + 2 * m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  refine ⟨⟨H8, ⟨H9, H10⟩, hp8.1⟩, ⟨⟨⟨⟨⟨hp1.1, ⟨H9, H10⟩, hp4.1⟩, hn2⟩, ⟨⟨hp1.1, H9, H10⟩, ⟨H9, H10⟩, hp5.1⟩, hn2⟩, H1⟩, fun _ => FnDeriv.ln lc H10 rfl, fun _ => FnDeriv.ln lc H10 rfl, fun _ => FnDeriv.ln lc H10 rfl⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (e * x) m * I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) * ((k1 : 𝕜) - 1))) / (I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ 2 * (b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + m ^ 2 + 2 * m + 1))) (L.fn.cos_sq_eq (d * (a + b * I.ln (c * P.pow x n)))) ?_
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H9)
  have hx2 : I.sin (d * (a + b * I.ln (c * P.pow x n))) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  rw [show b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + m ^ 2 + 2 * m + 1 = b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + (m + 1) ^ 2 by ring]
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize I.sin (d * (a + b * X3)) = X4 at *
  generalize X4 ^ k1 = X5 at *
  generalize I.cos (d * (a + b * X3)) = X6 at *
  generalize eD1 : b ^ 2 * d ^ 2 * e * n ^ 2 * (k1 : 𝕜) ^ 2 + e * (m + 1) ^ 2 = D1 at *
  generalize eD2 : b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + (m + 1) ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule15_fractional_real : rule15.HoldsF .real := rule15_reduction Laws.real .real

theorem rule16_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals := by
  refine L.reduction (derivative% rule16) rfl (by decide) fun env hc x hF => ?_
  simp only [rule16, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hp4 := L.int_pow (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜)) (r := I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (rfl)
  have hz1 : I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ (k1 - 1) = I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.cos (d * (a + b * I.ln (c * P.pow x n))))⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1 * 1) (r := I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.cos (d * (a + b * I.ln (c * P.pow x n))))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz1)
  have hp6 := L.int_pow (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1) (r := I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.cos (d * (a + b * I.ln (c * P.pow x n))))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz1)
  have hz2 : I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ (k1 - 2) = I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.int_pow (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1 * 1 + -1) (r := I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz2)
  have hp8 := L.int_pow (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1 * 2) (r := I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz2)
  simp only [hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, and_true]
  have hn1 : b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + m ^ 2 + 2 * m + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : b ^ 2 * d ^ 2 * e * n ^ 2 * (k1 : 𝕜) ^ 2 + e * (m + 1) ^ 2 ≠ 0 := by
    rw [show b ^ 2 * d ^ 2 * e * n ^ 2 * (k1 : 𝕜) ^ 2 + e * (m + 1) ^ 2 = e * (b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + m ^ 2 + 2 * m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  refine ⟨⟨H8, ⟨H9, H10⟩, hp8.1⟩, ⟨⟨⟨⟨⟨hp1.1, ⟨H9, H10⟩, hp4.1⟩, hn2⟩, ⟨⟨hp1.1, H9, H10⟩, ⟨H9, H10⟩, hp5.1⟩, hn2⟩, H1⟩, fun _ => FnDeriv.ln lc H10 rfl, fun _ => FnDeriv.ln lc H10 rfl, fun _ => FnDeriv.ln lc H10 rfl⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (e * x) m * I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) * ((k1 : 𝕜) - 1))) / (I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ 2 * (b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + m ^ 2 + 2 * m + 1))) (L.fn.cos_sq_eq (d * (a + b * I.ln (c * P.pow x n)))) ?_
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H9)
  have hx2 : I.cos (d * (a + b * I.ln (c * P.pow x n))) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  rw [show b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + m ^ 2 + 2 * m + 1 = b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + (m + 1) ^ 2 by ring]
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize I.cos (d * (a + b * X3)) = X4 at *
  generalize X4 ^ k1 = X5 at *
  generalize I.sin (d * (a + b * X3)) = X6 at *
  generalize eD1 : b ^ 2 * d ^ 2 * e * n ^ 2 * (k1 : 𝕜) ^ 2 + e * (m + 1) ^ 2 = D1 at *
  generalize eD2 : b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + (m + 1) ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule16_fractional_real : rule16.HoldsF .real := rule16_reduction Laws.real .real

theorem rule51_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule51.conditions rule51.body rule51.result rule51.integrals := by
  refine L.reduction (derivative% rule51) rfl (by decide) fun env hc x hF => ?_
  simp only [rule51, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "n" = n, env "b" = b at *
  obtain ⟨rfl, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨hp1.1, H6, H8⟩, ⟨⟨⟨⟨H6, H8⟩, mul_ne_zero (H2) (H3)⟩, H3⟩, fun _ => FnDeriv.ln lc H8 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow x n = X1 at *
  generalize I.ln (b * x) = X2 at *
  generalize I.sin (a * X1 * X2) = X3 at *
  field_simp
  ring

theorem rule51_fractional_real : rule51.HoldsF .real := rule51_reduction Laws.real .real

theorem rule52_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule52.conditions rule52.body rule52.result rule52.integrals := by
  refine L.reduction (derivative% rule52) rfl (by decide) fun env hc x hF => ?_
  simp only [rule52, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "n" = n, env "b" = b at *
  obtain ⟨rfl, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨hp1.1, H6, H8⟩, ⟨⟨⟨⟨H6, H8⟩, mul_ne_zero (H2) (H3)⟩, H3⟩, fun _ => FnDeriv.ln lc H8 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow x n = X1 at *
  generalize I.ln (b * x) = X2 at *
  generalize I.cos (a * X1 * X2) = X3 at *
  field_simp
  ring

theorem rule52_fractional_real : rule52.HoldsF .real := rule52_reduction Laws.real .real

end OSR.Rubi.S4_7_8
