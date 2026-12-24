module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_1_3.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: reductions of the release list -/

namespace OSR.Rubi.S1_2_1_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule73_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule73.conditions rule73.body rule73.result rule73.integrals := by
  refine L.reduction (derivative% rule73) rfl (by decide) fun env hc x hF => ?_
  simp only [rule73, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := f + g * x) (e := n + -1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨hp1.1, hp6.1⟩, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H5⟩, hp2.1⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : p + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule73_fractional_real : rule73.HoldsF .real := rule73_reduction Laws.real

theorem rule73_fractional_complex : rule73.HoldsF .complex := rule73_reduction Laws.complex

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
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨⟨H1, H2⟩, H3⟩, hp1.1⟩, ?_⟩
  have hx1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule35_fractional_real : rule35.HoldsF .real := rule35_reduction Laws.real

theorem rule35_fractional_complex : rule35.HoldsF .complex := rule35_reduction Laws.complex

theorem rule75_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule75.conditions rule75.body rule75.result rule75.integrals := by
  refine L.reduction (derivative% rule75) rfl (by decide) fun env hc x hF => ?_
  simp only [rule75, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := f + g * x) (e := n + -1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn2 : n + p + 1 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : c * ((-p) + -1 * n + -1 * 1) ≠ 0 := by
    rw [show c * ((-p) + -1 * n + -1 * 1) = (-1) * c * (n + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn2)
  have hn4 : c * e * ((-p) + -1 * n + -1 * 1) ≠ 0 := by
    rw [show c * e * ((-p) + -1 * n + -1 * 1) = (-1) * c * e * (n + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H2)) (hn2)
  refine ⟨⟨⟨H4, hp6.1⟩, H6⟩, ⟨⟨⟨⟨hp1.1, H5⟩, hp2.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn5 : (-p) + -1 * n + -1 * 1 ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : (-p) + -1 * n + -1 * 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule75_fractional_real : rule75.HoldsF .real := rule75_reduction Laws.real

theorem rule75_fractional_complex : rule75.HoldsF .complex := rule75_reduction Laws.complex

theorem rule38_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals := by
  refine L.reduction (derivative% rule38) rfl (by decide) fun env hc x hF => ?_
  simp only [rule38, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H3 (by linear_combination h)
  have hn3 : c * (p + 1) * (2 * c * d + -1 * b * e) ≠ 0 := by
    rw [show c * (p + 1) * (2 * c * d + -1 * b * e) = (-1) * (b * e - 2 * c * d) * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H2)) (H4)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H5, hp1.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn4 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : 2 * c * d + -1 * b * e = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule38_fractional_real : rule38.HoldsF .real := rule38_reduction Laws.real

theorem rule38_fractional_complex : rule38.HoldsF .complex := rule38_reduction Laws.complex

theorem rule41_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule41.conditions rule41.body rule41.result rule41.integrals := by
  refine L.reduction (derivative% rule41) rfl (by decide) fun env hc x hF => ?_
  simp only [rule41, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨H4, H5⟩, ⟨⟨⟨H4, hp1.1⟩, mul_ne_zero (H3) (H1)⟩, mul_ne_zero (mul_ne_zero (H3) (H2)) (H1)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule41_fractional_real : rule41.HoldsF .real := rule41_reduction Laws.real

theorem rule41_fractional_complex : rule41.HoldsF .complex := rule41_reduction Laws.complex

theorem rule57_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule57.conditions rule57.body rule57.result rule57.integrals := by
  refine L.reduction (derivative% rule57) rfl (by decide) fun env hc x hF => ?_
  simp only [rule57, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hn2 : (m + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show (m + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = (m + 1) * (a * e ^ 2 - b * d * e + c * d ^ 2) by ring]
    exact mul_ne_zero (H1) (hn1)
  refine ⟨⟨hp1.1, H4⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hn3 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule57_fractional_real : rule57.HoldsF .real := rule57_reduction Laws.real

theorem rule57_fractional_complex : rule57.HoldsF .complex := rule57_reduction Laws.complex

theorem rule97_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule97.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rule97.body) rule97.result rule97.integrals := by
  refine L.reduction_near (derivative% rule97) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule97, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨H1, H2⟩ := hc
  replace hN := hN.mono fun v hv => hv.2
  obtain ⟨hn3, ⟨H3, H4, H5⟩⟩ := hF
  have hn4 : a + b * x + c * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : I.root (f + g * x) 2 ≠ 0 := fun h => H5 (by linear_combination (d + e * x) * h)
  have hn6 : d + e * x ≠ 0 := fun h => H5 (by linear_combination I.root (f + g * x) 2 * h)
  have hn7 : (d + e * x) * I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show (d + e * x) * I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H3 hn4)) (hn5)) (hn6)
  have hn8 : I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne H3 hn4)) (hn5)
  refine ⟨⟨⟨⟨H4, H3⟩, hn7⟩, ⟨H4, H3⟩, hn8⟩, ⟨pow_ne_zero _ (H1), pow_ne_zero _ (H1)⟩, ?_⟩
  have hx1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := (L.root_ne H3 hn4)
  have hn9 : d + e * x ≠ 0 := fun h => hn6 (by linear_combination h)
  have hs1 := L.root_sq _ H3
  generalize I.root (a + b * x + c * x ^ 2) 2 = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  obtain rfl : a = -(b * x) - c * x ^ 2 + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule97_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" rule97.conditions rule97.body rule97.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule97, Conds, CondVal, Dom, val, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have h0 := hc.2
  by_cases h2 : c = 0
  · by_cases h1 : b = 0
    · exact .of_forall fun y => by simp_all
    · exact (eventually_ne_zero_linear a h1 x).mono fun y h => by simpa [h2] using h
  · exact eventually_ne_zero_quadratic a b h2 x

theorem rule97_v2fractional_real : CRule.HoldsFX rule97.heads rule97 .real :=
  ⟨by simp [Supported, rule97.heads], fun E _ => ⟨rule97_isolated (NearLaws.realWith E),
    (rule97_reduction (Laws.realWith E) (.realWith E)).away_one _⟩⟩

theorem rule97_v2fractional_complex : CRule.HoldsFX rule97.heads rule97 .complex :=
  ⟨by simp [Supported, rule97.heads], fun E _ => ⟨rule97_isolated (NearLaws.complexWith E),
    (rule97_reduction (Laws.complexWith E) (.complexWith E)).away_one _⟩⟩

theorem rule9_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.reduction (derivative% rule9) rfl (by decide) fun env hc x hF => ?_
  simp only [rule9, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2⟩ := hF
  refine ⟨⟨⟨H1, H2⟩, H1, H2⟩, ?_⟩
  ring

theorem rule9_fractional_real : rule9.HoldsF .real := rule9_reduction Laws.real

theorem rule9_fractional_complex : rule9.HoldsF .complex := rule9_reduction Laws.complex

theorem rule42_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule42.conditions rule42.body rule42.result rule42.integrals := by
  refine L.reduction (derivative% rule42) rfl (by decide) fun env hc x hF => ?_
  simp only [rule42, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  have hn1 : -g ≠ 0 := fun h => H1 (by linear_combination -h)
  obtain rfl : b = (-1) * 2 * c * f / -g := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := a + (-1) * 2 * c * f / -g * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + (-1) * 2 * c * f / -g * x + c * x ^ 2) p * (a + (-1) * 2 * c * f / -g * x + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + (-1) * 2 * c * f / -g * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + (-1) * 2 * c * f / -g * x + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H4, hp1.1⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + (-1) * 2 * c * f / -g * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule42_fractional_real : rule42.HoldsF .real := rule42_reduction Laws.real

theorem rule42_fractional_complex : rule42.HoldsF .complex := rule42_reduction Laws.complex

theorem rule54_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule54.conditions rule54.body rule54.result rule54.integrals := by
  refine L.reduction (derivative% rule54) rfl (by decide) fun env hc x hF => ?_
  simp only [rule54, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * (4 * a * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H2)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H3, hp1.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  have hn3 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule54_fractional_real : rule54.HoldsF .real := rule54_reduction Laws.real

theorem rule54_fractional_complex : rule54.HoldsF .complex := rule54_reduction Laws.complex

theorem rule63_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule63.conditions rule63.body rule63.result rule63.integrals := by
  refine L.reduction (derivative% rule63) rfl (by decide) fun env hc x hF => ?_
  simp only [rule63, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, hq2, H1, H2, H3, H4⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : n = (-1) * 2 * p - 1 := by linear_combination hq2
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := ((-1) * 2 * p - 1) + -1) (r := P.pow (f + g * x) ((-1) * 2 * p - 1) * (f + g * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := f + g * x) (e := ((-1) * 2 * p - 1) + -1 * 1) (r := P.pow (f + g * x) ((-1) * 2 * p - 1) * (f + g * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H3 (by linear_combination h)
  have hn3 : e * p * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c) * (d + e * x) ≠ 0 := by
    rw [show e * p * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c) * (d + e * x) = ((b * e - 2 * c * d) ^ 2 * p * (d + e * x)) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn2) (H4)) (H7)) (H2)
  have hn4 : d * e * p * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c) ≠ 0 := by
    rw [show d * e * p * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c) = (d * p * (b * e - 2 * c * d) ^ 2) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H4)) (pow_ne_zero _ hn2)) (H2)
  refine ⟨⟨hp4.1, H6⟩, ⟨⟨⟨H5, hp1.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn5 : b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c ≠ 0 := by
    rw [show b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c = ((b * e - 2 * c * d) ^ 2) / (e ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (pow_ne_zero _ hn2) (pow_ne_zero _ H2)
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X1 at *
  generalize P.pow (f + g * x) ((-1) * 2 * p - 1) = X2 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule63_fractional_real : rule63.HoldsF .real := rule63_reduction Laws.real

theorem rule63_fractional_complex : rule63.HoldsF .complex := rule63_reduction Laws.complex

theorem rule79_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule79.conditions rule79.body rule79.result rule79.integrals := by
  refine L.reduction (derivative% rule79) rfl (by decide) fun env hc x hF => ?_
  simp only [rule79, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2, H3, H4⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = 1 - p := by linear_combination hq2
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (1 - p) + -1 * 2) (r := P.pow (d + e * x) (1 - p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := (1 - p) + -1 * 2 + -1) (r := P.pow (d + e * x) (1 - p) * ((d + e * x) ^ 3)⁻¹) 1 (-3) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.shift (v := d + e * x) (e := (1 - p) + -1 * 1) (r := P.pow (d + e * x) (1 - p) * (d + e * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, and_true]
  have hn2 : b * e * g - c * d * g - c * e * f ≠ 0 := fun h => H4 (by linear_combination h)
  have hn3 : g * (n + 1) * (c * e * f + c * d * g + -1 * b * e * g) ≠ 0 := by
    rw [show g * (n + 1) * (c * e * f + c * d * g + -1 * b * e * g) = (-1) * (n + 1) * g * (b * e * g - c * d * g - c * e * f) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H2)) (hn2)
  refine ⟨⟨⟨hp7.1, hp2.1⟩, H7⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn4 : c * e * f + c * d * g + -1 * b * e * g ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize P.pow (d + e * x) (1 - p) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  generalize eD3 : c * e * f + c * d * g + -1 * b * e * g = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule79_fractional_real : rule79.HoldsF .real := rule79_reduction Laws.real

theorem rule79_fractional_complex : rule79.HoldsF .complex := rule79_reduction Laws.complex

theorem rule108_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule108.conditions rule108.body rule108.result rule108.integrals := by
  refine L.reduction_near (derivative% rule108) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule108, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  have hn1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := fun h => H5 (by linear_combination (d + e * x) * h)
  have hn3 : f + g * x ≠ 0 := by
    by_cases hg : g = 0
    · simpa [hg] using H1
    · exact fun h => E.quadratic f g 0 x
        (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1)
        (by simpa using hg) (by linear_combination 1 * h)
  have hn4 : f + g * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (hn1) ((L.root_ne H3 hn4))
  have hn6 : d + e * x ≠ 0 := fun h => H5 (by linear_combination I.root (a + b * x + c * x ^ 2) 2 * h)
  have hn7 : (d + e * x) * I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show (d + e * x) * I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) ((L.root_ne H3 hn4))) (hn6)
  refine ⟨⟨⟨⟨H3, H4⟩, hn5⟩, ⟨H3, H4⟩, hn7⟩, ⟨H2, H2⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne H3 hn4)
  have hn8 : d + e * x ≠ 0 := fun h => hn6 (by linear_combination h)
  have hs1 := L.root_sq _ H3
  generalize I.root (f + g * x) 2 = X1 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X2 at *
  obtain rfl : f = -(g * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule108_fractional_real : rule108.HoldsF .real := rule108_reduction Laws.real .real

theorem rule108_fractional_complex : rule108.HoldsF .complex := rule108_reduction Laws.complex .complex

theorem rule10_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  refine L.reduction_near (derivative% rule10) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule10, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hn1 : d + e * x ≠ 0 := by
    by_cases hg : e = 0
    · simpa [hg] using H1
    · exact fun h => E.quadratic d e 0 x
        (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1)
        (by simpa using hg) (by linear_combination 1 * h)
  have hn2 : f + g * x ≠ 0 := by
    by_cases hg : g = 0
    · simpa [hg] using H2
    · exact fun h => E.quadratic f g 0 x
        (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
        (by simpa using hg) (by linear_combination 1 * h)
  have hx1 : I.root (d + e * x) 2 ≠ 0 := L.root_ne H4 hn1
  have hx2 : I.root (f + g * x) 2 ≠ 0 := L.root_ne H5 hn2
  refine ⟨⟨⟨⟨H4, H5⟩, mul_ne_zero hx1 hx2⟩, ⟨H4, H5⟩, mul_ne_zero (mul_ne_zero hx1 hx2) H6⟩, ⟨H3, H3⟩, ?_⟩
  have hs1 := L.root_sq _ H4
  have hs2 := L.root_sq _ H5
  generalize I.root (d + e * x) 2 = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  have key : c * (X1 ^ 2 * X2 ^ 2) = e * g * (a + b * x + c * x ^ 2) + (c * d * f - a * e * g - b * e * g * x) := by
    linear_combination c * X2 ^ 2 * hs1 + c * (d + e * x) * hs2 + c * x * hq1
  generalize a + b * x + c * x ^ 2 = D1 at *
  field_simp
  linear_combination -key

theorem rule10_fractional_real : rule10.HoldsF .real := rule10_reduction Laws.real .real

theorem rule10_fractional_complex : rule10.HoldsF .complex := rule10_reduction Laws.complex .complex

theorem rule55_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule55.conditions rule55.body rule55.result rule55.integrals := by
  refine L.reduction (derivative% rule55) rfl (by decide) fun env hc x hF => ?_
  simp only [rule55, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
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
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hn3 : (p + 1) * (b ^ 2 + -1 * 4 * a * c) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show (p + 1) * (b ^ 2 + -1 * 4 * a * c) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = (-1) * (a * e ^ 2 - b * d * e + c * d ^ 2) * (4 * a * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (H3)
  refine ⟨⟨H4, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : b ^ 2 + -1 * 4 * a * c = D2 at *
  generalize eD3 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule55_fractional_real : rule55.HoldsF .real := rule55_reduction Laws.real

theorem rule55_fractional_complex : rule55.HoldsF .complex := rule55_reduction Laws.complex

theorem rule64_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule64.conditions rule64.body rule64.result rule64.integrals := by
  refine L.reduction (derivative% rule64) rfl (by decide) fun env hc x hF => ?_
  simp only [rule64, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := f + g * x) (e := n + -1 * 1 + -1) (r := P.pow (f + g * x) n * ((f + g * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := f + g * x) (e := n + -1 * 2) (r := P.pow (f + g * x) n * ((f + g * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H2 (by linear_combination h)
  have hn3 : p * (2 * c * d + -1 * b * e) * (d + e * x) ≠ 0 := by
    rw [show p * (2 * c * d + -1 * b * e) * (d + e * x) = (-1) * (b * e - 2 * c * d) * p * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H3)) (H6)
  have hn4 : p * e ^ 2 * (2 * c * d + -1 * b * e) ≠ 0 := by
    rw [show p * e ^ 2 * (2 * c * d + -1 * b * e) = (-1) * p * e ^ 2 * (b * e - 2 * c * d) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (pow_ne_zero _ H1)) (hn2)
  refine ⟨⟨hp5.1, H5⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn5 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : 2 * c * d + -1 * b * e = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule64_fractional_real : rule64.HoldsF .real := rule64_reduction Laws.real

theorem rule64_fractional_complex : rule64.HoldsF .complex := rule64_reduction Laws.complex

theorem rule76_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule76.conditions rule76.body rule76.result rule76.integrals := by
  refine L.reduction (derivative% rule76) rfl (by decide) fun env hc x hF => ?_
  simp only [rule76, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn2 : b * e * g - c * d * g - c * e * f ≠ 0 := fun h => H3 (by linear_combination h)
  have hn3 : (n + 1) * (c * e * f + c * d * g + -1 * b * e * g) ≠ 0 := by
    rw [show (n + 1) * (c * e * f + c * d * g + -1 * b * e * g) = (-1) * (n + 1) * (b * e * g - c * d * g - c * e * f) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn2)
  refine ⟨⟨⟨H4, hp2.1⟩, H6⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn4 : c * e * f + c * d * g + -1 * b * e * g ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  generalize eD3 : c * e * f + c * d * g + -1 * b * e * g = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule76_fractional_real : rule76.HoldsF .real := rule76_reduction Laws.real

theorem rule76_fractional_complex : rule76.HoldsF .complex := rule76_reduction Laws.complex

theorem rule80_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule80.conditions rule80.body rule80.result rule80.integrals := by
  refine L.reduction (derivative% rule80) rfl (by decide) fun env hc x hF => ?_
  simp only [rule80, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2, H3, H4⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = 1 - p := by linear_combination hq2
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (1 - p) + -1 * 2) (r := P.pow (d + e * x) (1 - p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := (1 - p) + -1 * 2 + -1) (r := P.pow (d + e * x) (1 - p) * ((d + e * x) ^ 3)⁻¹) 1 (-3) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.shift (v := d + e * x) (e := (1 - p) + -1 * 1) (r := P.pow (d + e * x) (1 - p) * (d + e * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, and_true]
  refine ⟨⟨⟨hp7.1, H6⟩, H7⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, mul_ne_zero (mul_ne_zero (H3) (H2)) (H4)⟩, mul_ne_zero (mul_ne_zero (H3) (H2)) (H4)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize P.pow (d + e * x) (1 - p) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : n + p + 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule80_fractional_real : rule80.HoldsF .real := rule80_reduction Laws.real

theorem rule80_fractional_complex : rule80.HoldsF .complex := rule80_reduction Laws.complex

theorem rule96_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule96.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rule96.body) rule96.result rule96.integrals := by
  refine L.reduction_near (derivative% rule96) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule96, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "f" = f, env "g" = g at *
  obtain ⟨H1, H2, H3⟩ := hc
  replace hN := hN.mono fun v hv => hv.2
  obtain ⟨hn4, ⟨⟨H4, H5⟩, H6, H7⟩⟩ := hF
  have hn1 := L.of_root_ne H6 H7
  have hp1 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn5 : a + b * x + c * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne H5 hn5)) (H7)
  refine ⟨⟨hp2.1, ⟨H6, H5⟩, hn6⟩, ⟨⟨⟨⟨⟨H4, H6⟩, H5⟩, mul_ne_zero (H1) (H3)⟩, mul_ne_zero (H1) (H3)⟩, fun _ => hn1, fun _ => hn5⟩, ?_⟩
  have hx1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := (L.root_ne H5 hn5)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X2 at *
  generalize I.root (f + g * x) 2 = X3 at *
  obtain rfl : a = -(b * x) - c * x ^ 2 + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X3 ^ 2) + g * x = D2 at *
  generalize eD3 : (-(b * x) - c * x ^ 2 + X2 ^ 2) + b * x + c * x ^ 2 = D3 at *
  generalize eD4 : 2 * m + 3 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rule96_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" rule96.conditions rule96.body rule96.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule96, Conds, CondVal, Dom, val, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have h0 := hc.2.1
  by_cases h2 : c = 0
  · by_cases h1 : b = 0
    · exact .of_forall fun y => by simp_all
    · exact (eventually_ne_zero_linear a h1 x).mono fun y h => by simpa [h2] using h
  · exact eventually_ne_zero_quadratic a b h2 x

theorem rule96_v2fractional_real : CRule.HoldsFX rule96.heads rule96 .real :=
  ⟨by simp [Supported, rule96.heads], fun E _ => ⟨rule96_isolated (NearLaws.realWith E),
    (rule96_reduction (Laws.realWith E) (.realWith E)).away_one _⟩⟩

theorem rule96_v2fractional_complex : CRule.HoldsFX rule96.heads rule96 .complex :=
  ⟨by simp [Supported, rule96.heads], fun E _ => ⟨rule96_isolated (NearLaws.complexWith E),
    (rule96_reduction (Laws.complexWith E) (.complexWith E)).away_one _⟩⟩

end

end OSR.Rubi.S1_2_1_3
