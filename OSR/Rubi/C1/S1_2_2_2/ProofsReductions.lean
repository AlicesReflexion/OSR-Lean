module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_2_2.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.2: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi.S1_2_2_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.reduction (derivative% rule2) rfl (by decide) fun env hc x hF => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2⟩ := hc
  obtain rfl : m = 1 - 2 * p := by linear_combination hq1
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d * x) (e := (1 - 2 * p) + -1 * 3) (r := P.pow (d * x) (1 - 2 * p) * ((d * x) ^ 3)⁻¹) 1 (-3) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (b * x ^ 2 + c * x ^ 4) p * (b * x ^ 2 + c * x ^ 4)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * x) (e := (1 - 2 * p) + -1 * 3 + -1) (r := P.pow (d * x) (1 - 2 * p) * ((d * x) ^ 4)⁻¹) 1 (-4) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (b * x ^ 2 + c * x ^ 4) p) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)⟩, ?_⟩
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination x * h)
  have hn2 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination d * h)
  generalize P.pow (b * x ^ 2 + c * x ^ 4) p = X1 at *
  generalize P.pow (d * x) (1 - 2 * p) = X2 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule2_fractional_real : rule2.HoldsF .real := (rule2_reduction Laws.real).noIntegrals

theorem rule2_fractional_complex : rule2.HoldsF .complex := (rule2_reduction Laws.complex).noIntegrals

theorem listRule3_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule3.conditions listRule3.body listRule3.result listRule3.integrals := by
  refine L.reduction (derivative% listRule3) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule3, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2, H3, H4⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H2)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = (-1) * 4 * p - 5 := by linear_combination hq2
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d * x) (e := ((-1) * 4 * p - 5) + 1) (r := P.pow (d * x) ((-1) * 4 * p - 5) * (d * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := -b ^ 2 / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (-b ^ 2 / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4) p * (-b ^ 2 / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * x) (e := ((-1) * 4 * p - 5) + 1 + -1) (r := P.pow (d * x) ((-1) * 4 * p - 5)) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := -b ^ 2 / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (-b ^ 2 / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination x * h)
  have hn3 : b + 2 * c * x ^ 2 ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4 = (b + 2 * c * x ^ 2) * ((b + 2 * c * x ^ 2) / (4 * c)) by (field_simp <;> ring), h, zero_mul])
  have hn4 : d * (((-1) * 4 * p - 5) + 3) * (2 * (-b ^ 2 / ((-1) * 4 * c)) + b * x ^ 2) ≠ 0 := by
    rw [show d * (((-1) * 4 * p - 5) + 3) * (2 * (-b ^ 2 / ((-1) * 4 * c)) + b * x ^ 2) = ((-1) * (2 * p + 1) * b * d * (b + 2 * c * x ^ 2)) / (c) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H1)) (hn2)) (hn3)) (H2)
  have hn5 : 2 * (-b ^ 2 / ((-1) * 4 * c)) * d * (((-1) * 4 * p - 5) + 3) * (p + 1) ≠ 0 := by
    rw [show 2 * (-b ^ 2 / ((-1) * 4 * c)) * d * (((-1) * 4 * p - 5) + 3) * (p + 1) = ((-1) * d * (p + 1) * (2 * p + 1) * b ^ 2) / (c) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H4)) (H3)) (pow_ne_zero _ H1)) (H2)
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hn4⟩, ⟨hp1.1, hp2.1⟩, hn5⟩, ?_⟩
  have hn6 : ((-1) * 4 * p - 5) + 3 ≠ 0 := by
    rw [show ((-1) * 4 * p - 5) + 3 = (-2) * (2 * p + 1) by ring]
    exact mul_ne_zero (by norm_num) (H3)
  have hn7 : 2 * (-b ^ 2 / ((-1) * 4 * c)) + b * x ^ 2 ≠ 0 := by
    rw [show 2 * (-b ^ 2 / ((-1) * 4 * c)) + b * x ^ 2 = (b * (b + 2 * c * x ^ 2)) / (2 * c) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (H1) (hn3)) (mul_ne_zero (by norm_num) (H2))
  generalize P.pow (-b ^ 2 / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4) p = X1 at *
  generalize P.pow (d * x) ((-1) * 4 * p - 5) = X2 at *
  generalize eD1 : ((-1) * 4 * p - 5) + 3 = D1 at *
  generalize eD2 : 2 * (-b ^ 2 / ((-1) * 4 * c)) + b * x ^ 2 = D2 at *
  generalize eD3 : p + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem listRule3_fractional_real : listRule3.HoldsF .real := (listRule3_reduction Laws.real).noIntegrals

theorem listRule3_fractional_complex : listRule3.HoldsF .complex := (listRule3_reduction Laws.complex).noIntegrals

theorem rule36_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule36.conditions rule36.body rule36.result rule36.integrals := by
  refine L.reduction (derivative% rule36) rfl (by decide) fun env hc x hF => ?_
  simp only [rule36, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  simp only [show (b ^ 2 + -1 * 4 * a * c : 𝕜) = b ^ 2 + -4 * a * c from by ring]
  have hn1 := L.of_root_ne H4 H5
  refine ⟨⟨⟨H4, H5⟩, H1, H4, H5⟩, ⟨⟨⟨H1, mul_ne_zero (by norm_num) (H3)⟩, mul_ne_zero (by norm_num) (H3)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  generalize I.root (b ^ 2 + -4 * a * c) 2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  field_simp
  ring

theorem rule36_fractional_real : rule36.HoldsF .real := rule36_reduction Laws.real

theorem rule36_fractional_complex : rule36.HoldsF .complex := rule36_reduction Laws.complex

theorem rule35_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals := by
  refine L.reduction (derivative% rule35) rfl (by decide) fun env hc x hF => ?_
  simp only [rule35, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hn1 := L.of_root_ne H4 H5
  refine ⟨⟨⟨H4, H5⟩, ⟨H1, H2⟩, H4, H5⟩, ⟨⟨⟨⟨H1, H2⟩, H3⟩, ⟨H1, H2⟩, H3⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
  generalize I.root (c * a⁻¹) 2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  field_simp
  ring

theorem rule35_fractional_real : rule35.HoldsF .real := rule35_reduction Laws.real

theorem rule35_fractional_complex : rule35.HoldsF .complex := rule35_reduction Laws.complex

end

end OSR.Rubi.S1_2_2_2
