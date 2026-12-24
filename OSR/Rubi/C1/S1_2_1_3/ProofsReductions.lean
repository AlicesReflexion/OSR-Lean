module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_1_3.Stated
public import OSR.Rubi.C1.S1_2_1_3.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi.S1_2_1_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule70_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule70.conditions rule70.body rule70.result rule70.integrals := by
  refine L.reduction (derivative% rule70) rfl (by decide) fun env hc x hF => ?_
  simp only [rule70, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, hq3, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain rfl : n = -p - 2 := by linear_combination -hq3
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := (-p - 2) + 1) (r := P.pow (f + g * x) (-p - 2) * (f + g * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := f + g * x) (e := (-p - 2) + 1 + -1) (r := P.pow (f + g * x) (-p - 2)) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn2 : b * e * g - c * d * g - c * e * f ≠ 0 := fun h => H2 (by linear_combination h)
  have hn3 : ((-p - 2) + 1) * (c * e * f + c * d * g + -1 * b * e * g) ≠ 0 := by
    rw [show ((-p - 2) + 1) * (c * e * f + c * d * g + -1 * b * e * g) = (b * e * g - c * d * g - c * e * f) * (p + 1) by ring]
    exact mul_ne_zero (hn2) (H3)
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn4 : (-p - 2) + 1 ≠ 0 := fun h => H3 (by linear_combination -h)
  have hn5 : c * e * f + c * d * g + -1 * b * e * g ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize P.pow (f + g * x) (-p - 2) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-p - 2) + 1 = D2 at *
  generalize eD3 : c * e * f + c * d * g + -1 * b * e * g = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule70_fractional_real : rule70.HoldsF .real := (rule70_reduction Laws.real).noIntegrals

theorem rule70_fractional_complex : rule70.HoldsF .complex := (rule70_reduction Laws.complex).noIntegrals

theorem rule46_old_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule46_old.conditions rule46_old.body rule46_old.result rule46_old.integrals := by
  refine L.reduction (derivative% rule46_old) rfl (by decide) fun env hc x hF => ?_
  simp only [rule46_old, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (-1) * 2 * p - 3 := by linear_combination hq1
  have hn1 : (-1) * 2 * e * g ≠ 0 := by
    rw [show (-1) * 2 * e * g = (-2) * e * g by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)
  obtain rfl : a = (-(b * d * g) - b * e * f + 2 * c * d * f) / ((-1) * 2 * e * g) := (eq_div_iff (hn1)).2 (by linear_combination hq2)
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + 1) (r := P.pow (d + e * x) ((-1) * 2 * p - 3) * (d + e * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := (-(b * d * g) - b * e * f + 2 * c * d * f) / ((-1) * 2 * e * g) + b * x + c * x ^ 2) (e := p + 1) (r := P.pow ((-(b * d * g) - b * e * f + 2 * c * d * f) / ((-1) * 2 * e * g) + b * x + c * x ^ 2) p * ((-(b * d * g) - b * e * f + 2 * c * d * f) / ((-1) * 2 * e * g) + b * x + c * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + 1 + -1) (r := P.pow (d + e * x) ((-1) * 2 * p - 3)) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := (-(b * d * g) - b * e * f + 2 * c * d * f) / ((-1) * 2 * e * g) + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow ((-(b * d * g) - b * e * f + 2 * c * d * f) / ((-1) * 2 * e * g) + b * x + c * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H3 (by linear_combination h)
  have hn3 : d * g - e * f ≠ 0 := fun h => H4 (by linear_combination h)
  have hn4 : 2 * (p + 1) * (c * d ^ 2 + -1 * b * d * e + (-(b * d * g) - b * e * f + 2 * c * d * f) / ((-1) * 2 * e * g) * e ^ 2) ≠ 0 := by
    rw [show 2 * (p + 1) * (c * d ^ 2 + -1 * b * d * e + (-(b * d * g) - b * e * f + 2 * c * d * f) / ((-1) * 2 * e * g) * e ^ 2) = ((-1) * (b * e - 2 * c * d) * (d * g - e * f) * (p + 1)) / (g) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)) (H5)) (H2)
  refine ⟨⟨⟨hp1.1, hp2.1⟩, hn4⟩, ?_⟩
  have hn5 : c * d ^ 2 + -1 * b * d * e + (-(b * d * g) - b * e * f + 2 * c * d * f) / ((-1) * 2 * e * g) * e ^ 2 ≠ 0 := by
    rw [show c * d ^ 2 + -1 * b * d * e + (-(b * d * g) - b * e * f + 2 * c * d * f) / ((-1) * 2 * e * g) * e ^ 2 = ((-1) * (d * g - e * f) * (b * e - 2 * c * d)) / (2 * g) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn3)) (hn2)) (mul_ne_zero (by norm_num) (H2))
  generalize P.pow ((-(b * d * g) - b * e * f + 2 * c * d * f) / ((-1) * 2 * e * g) + b * x + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) ((-1) * 2 * p - 3) = X2 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + -1 * b * d * e + (-(b * d * g) - b * e * f + 2 * c * d * f) / ((-1) * 2 * e * g) * e ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule46_old_fractional_real : rule46_old.HoldsF .real := (rule46_old_reduction Laws.real).noIntegrals

theorem rule46_old_fractional_complex : rule46_old.HoldsF .complex := (rule46_old_reduction Laws.complex).noIntegrals

theorem rule45_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule45.conditions rule45.body rule45.result rule45.integrals := by
  refine L.reduction (derivative% rule45) rfl (by decide) fun env hc x hF => ?_
  simp only [rule45, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, H3⟩ := hc
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨hF, ⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (H1))) (H2)) (H3)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (H1))) (H3)⟩, ?_⟩
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : 2 * p + 3 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule45_fractional_real : rule45.HoldsF .real := rule45_reduction Laws.real

theorem rule45_fractional_complex : rule45.HoldsF .complex := rule45_reduction Laws.complex

theorem rule50_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule50.conditions rule50.body rule50.result rule50.integrals := by
  refine L.reduction (derivative% rule50) rfl (by decide) fun env hc x hF => ?_
  simp only [rule50, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : e ^ 2 * (m + 1) * (m + 2 * p + 2) ≠ 0 := by
    rw [show e ^ 2 * (m + 1) * (m + 2 * p + 2) = (m + 1) * e ^ 2 * (m + 2 * p + 2) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (pow_ne_zero _ H2)) (H3)
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H5⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : m + 2 * p + 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule50_fractional_real : rule50.HoldsF .real := rule50_reduction Laws.real

theorem rule50_fractional_complex : rule50.HoldsF .complex := rule50_reduction Laws.complex

theorem rule51_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule51.conditions rule51.body rule51.result rule51.integrals := by
  refine L.reduction (derivative% rule51) rfl (by decide) fun env hc x hF => ?_
  simp only [rule51, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H5, hp4.1⟩, ⟨⟨⟨hp1.1, H6⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (pow_ne_zero _ (H1))) (H3)) (H4)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (pow_ne_zero _ (H1))) (H3)) (H4)⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  generalize eD3 : m + 2 * p + 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule51_fractional_real : rule51.HoldsF .real := rule51_reduction Laws.real

theorem rule51_fractional_complex : rule51.HoldsF .complex := rule51_reduction Laws.complex

theorem rule95_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule95.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rule95.body) rule95.result rule95.integrals := by
  refine L.reduction_near (derivative% rule95) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule95, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  replace hN := hN.mono fun v hv => hv.2
  obtain ⟨hn3, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn4 : a + b * x + c * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : g ^ 2 - 4 * f * 0 ≠ 0 := by
    rw [show g ^ 2 - 4 * f * 0 = g ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn6 : f + g * x ≠ 0 := fun h => E.quadratic f g 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn5 (by linear_combination 1 * h)
  have hn7 : f + g * x ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn8 : I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne H7 hn4)) ((L.root_ne H6 hn7))
  refine ⟨⟨H5, ⟨H6, H7⟩, hn8⟩, ⟨⟨⟨⟨⟨hp1.1, H6⟩, H7⟩, mul_ne_zero (H1) (H4)⟩, mul_ne_zero (H1) (H4)⟩, fun _ => hn7, fun _ => hn4⟩, ?_⟩
  have hx1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := (L.root_ne H7 hn4)
  have hx2 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne H6 hn7)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) - c * x ^ 2 + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X2 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(b * x) - c * x ^ 2 + X3 ^ 2) + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : 2 * m + 5 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule95_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" rule95.conditions rule95.body rule95.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule95, Conds, CondVal, Dom, val, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have h0 := hc.2.2.1
  by_cases h2 : c = 0
  · by_cases h1 : b = 0
    · exact .of_forall fun y => by simp_all
    · exact (eventually_ne_zero_linear a h1 x).mono fun y h => by simpa [h2] using h
  · exact eventually_ne_zero_quadratic a b h2 x

theorem rule95_v2fractional_real : CRule.HoldsFX rule95.heads rule95 .real :=
  ⟨by simp [Supported, rule95.heads], fun E _ => ⟨rule95_isolated (NearLaws.realWith E),
    (rule95_reduction (Laws.realWith E) (.realWith E)).away_one _⟩⟩

theorem rule95_v2fractional_complex : CRule.HoldsFX rule95.heads rule95 .complex :=
  ⟨by simp [Supported, rule95.heads], fun E _ => ⟨rule95_isolated (NearLaws.complexWith E),
    (rule95_reduction (Laws.complexWith E) (.complexWith E)).away_one _⟩⟩

theorem rule78_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule78.conditions rule78.body rule78.result rule78.integrals := by
  refine L.reduction (derivative% rule78) rfl (by decide) fun env hc x hF => ?_
  simp only [rule78, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
    env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, hq3, H1, H2, H3⟩ := hc
  obtain rfl : m = 1 - p := by linear_combination hq2
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := 1 - p + -1 * 2)
      (r := P.pow (d + e * x) (1 - p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x))
      1 1 H5 rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1)
      (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := 1 - p + -1 * 2 + -1)
      (r := P.pow (d + e * x) (1 - p) * ((d + e * x) ^ 3)⁻¹) 1 (-3) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp6 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1)
      (r := P.pow (a + b * x + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, mul_ne_zero (mul_ne_zero H2 H3) H1⟩, ?_⟩
  have hx : d + e * x ≠ 0 := L.pow.ne_zero _ _ H4
  have key : e ^ 2 * ((-p - 1) * e * (f + g * x) * (a + b * x + c * x ^ 2) +
      (n + 1) * g * (d + e * x) * (a + b * x + c * x ^ 2) +
      (p + 1) * (d + e * x) * (f + g * x) * (b + 2 * c * x)) -
      c * g * (n + p + 2) * (d + e * x) ^ 3 = 0 := by
    linear_combination (d * g * n + d * g - e * f * p - e * f + e * g * n * x - e * g * p * x) *
      hq1 + (d + e * x) ^ 2 * hq3
  generalize P.pow (d + e * x) (1 - p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : n + p + 2 = D2 at *
  field_simp
  linear_combination X1 * X2 * X3 * key

theorem rule78_fractional_real : rule78.HoldsF .real := (rule78_reduction Laws.real).noIntegrals

theorem rule78_fractional_complex : rule78.HoldsF .complex := (rule78_reduction Laws.complex).noIntegrals

theorem rule37_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  refine L.reduction (derivative% rule37) rfl (by decide) fun env hc x hF => ?_
  simp only [rule37, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hn2 : c * e * m + 2 * c * e * p + 2 * c * e ≠ 0 := by
    rw [show c * e * m + 2 * c * e * p + 2 * c * e = c * e * (m + 2 * p + 2) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H1)) (H3)
  obtain rfl : f = g * (b * e * m + b * e * p + b * e - c * d * m) / (c * e * m + 2 * c * e * p + 2 * c * e) := (eq_div_iff (hn2)).2 (by linear_combination hq2)
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H4, hp1.1⟩, mul_ne_zero (H2) (H3)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn3 : (c * e * m + 2 * c * e * p + 2 * c * e) ≠ 0 := by
    rw [show (c * e * m + 2 * c * e * p + 2 * c * e) = c * e * (m + 2 * p + 2) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H1)) (H3)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 2 = D2 at *
  generalize eD3 : (c * e * m + 2 * c * e * p + 2 * c * e) = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule37_fractional_real : rule37.HoldsF .real := (rule37_reduction Laws.real).noIntegrals

theorem rule37_fractional_complex : rule37.HoldsF .complex := (rule37_reduction Laws.complex).noIntegrals

theorem rule43_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule43.conditions rule43.body rule43.result rule43.integrals := by
  refine L.reduction (derivative% rule43) rfl (by decide) fun env hc x hF => ?_
  simp only [rule43, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : (-1) * 2 * c * e * g ≠ 0 := by
    rw [show (-1) * 2 * c * e * g = (-2) * c * e * g by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H2)) (H3)
  obtain rfl : a = (-(b ^ 2 * e * g * p) - 2 * b ^ 2 * e * g + 2 * b * c * d * g * p + 3 * b * c * d * g + 2 * b * c * e * f * p + 3 * b * c * e * f - 4 * c ^ 2 * d * f * p - 6 * c ^ 2 * d * f) / ((-1) * 2 * c * e * g) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hp1 := L.shift (v := (-(b ^ 2 * e * g * p) - 2 * b ^ 2 * e * g + 2 * b * c * d * g * p + 3 * b * c * d * g + 2 * b * c * e * f * p + 3 * b * c * e * f - 4 * c ^ 2 * d * f * p - 6 * c ^ 2 * d * f) / ((-1) * 2 * c * e * g) + b * x + c * x ^ 2) (e := p + 1) (r := P.pow ((-(b ^ 2 * e * g * p) - 2 * b ^ 2 * e * g + 2 * b * c * d * g * p + 3 * b * c * d * g + 2 * b * c * e * f * p + 3 * b * c * e * f - 4 * c ^ 2 * d * f * p - 6 * c ^ 2 * d * f) / ((-1) * 2 * c * e * g) + b * x + c * x ^ 2) p * ((-(b ^ 2 * e * g * p) - 2 * b ^ 2 * e * g + 2 * b * c * d * g * p + 3 * b * c * d * g + 2 * b * c * e * f * p + 3 * b * c * e * f - 4 * c ^ 2 * d * f * p - 6 * c ^ 2 * d * f) / ((-1) * 2 * c * e * g) + b * x + c * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := (-(b ^ 2 * e * g * p) - 2 * b ^ 2 * e * g + 2 * b * c * d * g * p + 3 * b * c * d * g + 2 * b * c * e * f * p + 3 * b * c * e * f - 4 * c ^ 2 * d * f * p - 6 * c ^ 2 * d * f) / ((-1) * 2 * c * e * g) + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow ((-(b ^ 2 * e * g * p) - 2 * b ^ 2 * e * g + 2 * b * c * d * g * p + 3 * b * c * d * g + 2 * b * c * e * f * p + 3 * b * c * e * f - 4 * c ^ 2 * d * f * p - 6 * c ^ 2 * d * f) / ((-1) * 2 * c * e * g) + b * x + c * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn3 : 2 * c ^ 2 * (p + 1) * (2 * p + 3) ≠ 0 := by
    rw [show 2 * c ^ 2 * (p + 1) * (2 * p + 3) = 2 * (p + 1) * (2 * p + 3) * c ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H5)) (pow_ne_zero _ H4)
  refine ⟨⟨hp1.1, hn3⟩, ?_⟩
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow ((-(b ^ 2 * e * g * p) - 2 * b ^ 2 * e * g + 2 * b * c * d * g * p + 3 * b * c * d * g + 2 * b * c * e * f * p + 3 * b * c * e * f - 4 * c ^ 2 * d * f * p - 6 * c ^ 2 * d * f) / ((-1) * 2 * c * e * g) + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : 2 * p + 3 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule43_fractional_real : rule43.HoldsF .real := (rule43_reduction Laws.real).noIntegrals

theorem rule43_fractional_complex : rule43.HoldsF .complex := (rule43_reduction Laws.complex).noIntegrals

theorem rule69_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule69.conditions rule69.body rule69.result rule69.integrals := by
  refine L.reduction (derivative% rule69) rfl (by decide) fun env hc x hF => ?_
  simp only [rule69, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, hq3, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  have hn2 : c * e ≠ 0 := by
    rw [show c * e = c * e by ring]
    exact mul_ne_zero (H3) (H2)
  obtain rfl : f = g * (b * e - c * d) / (c * e) := (eq_div_iff (hn2)).2 (by linear_combination hq3)
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := g * (b * e - c * d) / (c * e) + g * x) (e := n + -1) (r := P.pow (g * (b * e - c * d) / (c * e) + g * x) n * (g * (b * e - c * d) / (c * e) + g * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn3 : n + p + 1 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn4 : c * ((-p) + -1 * n + -1 * 1) ≠ 0 := by
    rw [show c * ((-p) + -1 * n + -1 * 1) = (-1) * c * (n + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn3)
  refine ⟨⟨⟨⟨hp1.1, H5⟩, hp2.1⟩, hn4⟩, ?_⟩
  have hn5 : g ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
    rw [show g * (b * e - c * d) / (c * e) + g * x = g * ((b * e - c * d + c * e * x) / (c * e)) by (field_simp <;> ring), h, zero_mul])
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx2 : g * (b * e - c * d) / (c * e) + g * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn6 : (-p) + -1 * n + -1 * 1 ≠ 0 := fun h => hn3 (by linear_combination -h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (g * (b * e - c * d) / (c * e) + g * x) n = X2 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : g * (b * e - c * d) / (c * e) + g * x = D2 at *
  generalize eD3 : (-p) + -1 * n + -1 * 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule69_fractional_real : rule69.HoldsF .real := (rule69_reduction Laws.real).noIntegrals

theorem rule69_fractional_complex : rule69.HoldsF .complex := (rule69_reduction Laws.complex).noIntegrals

end

end OSR.Rubi.S1_2_1_3
