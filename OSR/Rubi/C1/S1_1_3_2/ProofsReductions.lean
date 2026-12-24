module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_2.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi.S1_1_3_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule92_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule92.conditions rule92.body rule92.result rule92.integrals := by
  refine L.reduction (derivative% rule92) rfl (by decide) fun env hc x hF => ?_
  simp only [rule92, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, H1, H2⟩ := hc
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨⟨H3, H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hp4 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x n) (e := p + -1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x n) p * (-(a2 * b1) / b2 + b1 * P.pow x n)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := a2 + b2 * P.pow x n) (e := p + -1) (r := P.pow (a2 + b2 * P.pow x n) p * (a2 + b2 * P.pow x n)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x n) (e := p + -1 * 1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x n) p * (-(a2 * b1) / b2 + b1 * P.pow x n)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.shift (v := a2 + b2 * P.pow x n) (e := p + -1 * 1) (r := P.pow (a2 + b2 * P.pow x n) p * (a2 + b2 * P.pow x n)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2, and_true]
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination x * h)
  have hn2 : c * (m + 2 * n * p + 1) ≠ 0 := by
    rw [show c * (m + 2 * n * p + 1) = c * (m + 2 * n * p + 1) by ring]
    exact mul_ne_zero (hn1) (H1)
  refine ⟨⟨⟨H3, H4, hp6.1⟩, H4, hp7.1⟩, ⟨⟨⟨⟨hp1.1, H4, H5⟩, H4, H7⟩, hn2⟩, H1⟩, ?_⟩
  have hn3 : b1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
    rw [show -(a2 * b1) / b2 + b1 * P.pow x n = b1 * ((P.pow x n * b2 - a2) / b2) by (generalize P.pow x n = X2 at *; field_simp <;> ring), h, zero_mul])
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx2 : -(a2 * b1) / b2 + b1 * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : a2 + b2 * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (c * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X2) p = X3 at *
  generalize P.pow (a2 + b2 * X2) p = X4 at *
  generalize eD1 : -(a2 * b1) / b2 + b1 * X2 = D1 at *
  generalize eD2 : a2 + b2 * X2 = D2 at *
  generalize eD3 : m + 2 * n * p + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule92_fractional_real : rule92.HoldsF .real := rule92_reduction Laws.real

theorem rule92_fractional_complex : rule92.HoldsF .complex := rule92_reduction Laws.complex

theorem rule94_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule94.conditions rule94.body rule94.result rule94.integrals := by
  refine L.reduction (derivative% rule94) rfl (by decide) fun env hc x hF => ?_
  simp only [rule94, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H3)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hp4 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x n) (e := p + 1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x n) p * (-(a2 * b1) / b2 + b1 * P.pow x n)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1) (r := P.pow (a2 + b2 * P.pow x n) p * (a2 + b2 * P.pow x n)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x n) (e := p + 1 + -1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x n) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1 + -1) (r := P.pow (a2 + b2 * P.pow x n) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2, and_true]
  have hn1 : b1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show -(a2 * b1) / b2 + b1 * P.pow x n = b1 * ((P.pow x n * b2 - a2) / b2) by (generalize P.pow x n = X2 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination x * h)
  have hn3 : 2 * (-(a2 * b1) / b2) * a2 * c * n * (p + 1) ≠ 0 := by
    rw [show 2 * (-(a2 * b1) / b2) * a2 * c * n * (p + 1) = ((-2) * b1 * c * n * (p + 1) * a2 ^ 2) / (b2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (H1)) (H4)) (pow_ne_zero _ H2)) (H3)
  have hn4 : 2 * (-(a2 * b1) / b2) * a2 * n * (p + 1) ≠ 0 := by
    rw [show 2 * (-(a2 * b1) / b2) * a2 * n * (p + 1) = ((-2) * b1 * n * (p + 1) * a2 ^ 2) / (b2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H1)) (H4)) (pow_ne_zero _ H2)) (H3)
  refine ⟨⟨⟨H5, H6, hp4.1⟩, H6, hp5.1⟩, ⟨⟨⟨⟨hp1.1, H6, hp4.1⟩, H6, hp5.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (c * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X2) p = X3 at *
  generalize P.pow (a2 + b2 * X2) p = X4 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule94_fractional_real : rule94.HoldsF .real := rule94_reduction Laws.real

theorem rule94_fractional_complex : rule94.HoldsF .complex := rule94_reduction Laws.complex

theorem rule48_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule48.conditions rule48.body rule48.result rule48.integrals := by
  refine L.reduction (derivative% rule48) rfl (by decide) fun env hc x hF => ?_
  simp only [rule48, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hn1 := L.of_root_ne H4 H5
  refine ⟨⟨⟨H4, H5⟩, ⟨H1, H2⟩, H4, H5⟩, ⟨⟨⟨⟨H1, H2⟩, H3⟩, ⟨H1, H2⟩, H3⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
  generalize I.root (-1 * b * a⁻¹) 2 = X1 at *
  generalize I.root (a + b * x ^ 4) 2 = X2 at *
  field_simp
  ring

theorem rule48_fractional_real : rule48.HoldsF .real := rule48_reduction Laws.real

theorem rule48_fractional_complex : rule48.HoldsF .complex := rule48_reduction Laws.complex

end

end OSR.Rubi.S1_1_3_2
