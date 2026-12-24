module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_2_9.Stated
public import OSR.Toolkit.HalfShift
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

/-! # Rubi section 1.1.2.9: reductions with denominators as their only conditions -/

namespace OSR.Rubi.S1_1_2_9

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule14_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.reduction (derivative% rule14) rfl (by decide) fun env hc x hF => ?_
  simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  exact ⟨⟨H1, H2⟩, H3⟩

theorem rule14_fractional_real : rule14.HoldsF .real := rule14_reduction Laws.real

theorem rule14_fractional_complex : rule14.HoldsF .complex := rule14_reduction Laws.complex

theorem rule20_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  refine L.reduction (derivative% rule20) rfl (by decide) fun env hc x hF => ?_
  simp only [rule20, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + -1 * 2) (r := P.pow (f + g * x) n * ((f + g * x) ^ 2)⁻¹) 1 (-2) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, ⟨hp1.1, hp2.1⟩, H4⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : a + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule20_fractional_real : rule20.HoldsF .real := rule20_reduction Laws.real

theorem rule20_fractional_complex : rule20.HoldsF .complex := rule20_reduction Laws.complex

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
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  refine ⟨⟨H3, H1, H2⟩, ?_⟩
  ring

theorem rule78_fractional_real : rule78.HoldsF .real := rule78_reduction Laws.real

theorem rule78_fractional_complex : rule78.HoldsF .complex := rule78_reduction Laws.complex

theorem rule96_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule96.conditions rule96.body rule96.result rule96.integrals := by
  refine L.reduction (derivative% rule96) rfl (by decide) fun env hc x hF => ?_
  simp only [rule96, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 2 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ 3)⁻¹) 1 (-3) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 3) (r := P.pow (d + e * x) m * ((d + e * x) ^ 3)⁻¹) 1 (-3) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : 2 * m - 1 ≠ 0 := fun h => H3 (by linear_combination h)
  have hn2 : c * g * (2 * m + -1 * 1) ≠ 0 := by
    rw [show c * g * (2 * m + -1 * 1) = c * g * (2 * m - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H1)) (hn1)
  have hn3 : I.root (f + g * x) 2 ≠ 0 := fun h => H7 (by linear_combination I.root (a + c * x ^ 2) 2 * h)
  have hn4 := L.of_root_ne H5 hn3
  have hn5 : f + g * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (a + c * x ^ 2) 2 ≠ 0 := fun h => H7 (by linear_combination I.root (f + g * x) 2 * h)
  have hn7 := L.of_root_ne H6 hn6
  have hn8 : a + c * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨hp3.1, ⟨H5, H6⟩, H7⟩, ⟨⟨⟨⟨⟨hp1.1, H5⟩, H6⟩, hn2⟩, hn2⟩, fun _ => hn5, fun _ => hn8⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn9 : 2 * m + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(c * x ^ 2) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X2 ^ 2) + g * x = D2 at *
  generalize eD3 : (-(c * x ^ 2) + X3 ^ 2) + c * x ^ 2 = D3 at *
  generalize eD4 : 2 * m + -1 * 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rule96_fractional_real : rule96.HoldsF .real := rule96_reduction Laws.real

theorem rule96_fractional_complex : rule96.HoldsF .complex := rule96_reduction Laws.complex

theorem rule112_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule112.conditions rule112.body rule112.result rule112.integrals := by
  refine L.reduction (derivative% rule112) rfl (by decide) fun env hc x hF => ?_
  simp only [rule112, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  exact ⟨⟨H1, H2⟩, H3⟩

theorem rule112_fractional_real : rule112.HoldsF .real := rule112_reduction Laws.real

theorem rule112_fractional_complex : rule112.HoldsF .complex := rule112_reduction Laws.complex

theorem rule15_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  refine L.reduction (derivative% rule15) rfl (by decide) fun env hc x hF => ?_
  simp only [rule15, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨hp2.1, H4⟩, ⟨⟨H3, mul_ne_zero (H1) (H2)⟩, H1⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow (d + e * x) m = X1 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : a + c * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule15_fractional_real : rule15.HoldsF .real := rule15_reduction Laws.real

theorem rule15_fractional_complex : rule15.HoldsF .complex := rule15_reduction Laws.complex

theorem rule21_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals := by
  refine L.reduction (derivative% rule21) rfl (by decide) fun env hc x hF => ?_
  simp only [rule21, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, ⟨hp1.1, hp2.1⟩, H4⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : a + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule21_fractional_real : rule21.HoldsF .real := rule21_reduction Laws.real

theorem rule21_fractional_complex : rule21.HoldsF .complex := rule21_reduction Laws.complex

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
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2⟩ := hc
  have hp1 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨hp1.1, ⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)⟩, ?_⟩
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule37_fractional_real : rule37.HoldsF .real := rule37_reduction Laws.real

theorem rule37_fractional_complex : rule37.HoldsF .complex := rule37_reduction Laws.complex

theorem rule46_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule46.conditions rule46.body rule46.result rule46.integrals := by
  refine L.reduction (derivative% rule46) rfl (by decide) fun env hc x hF => ?_
  simp only [rule46, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2⟩ := hF
  refine ⟨⟨H2, H1⟩, ?_⟩
  ring

theorem rule46_fractional_real : rule46.HoldsF .real := rule46_reduction Laws.real

theorem rule46_fractional_complex : rule46.HoldsF .complex := rule46_reduction Laws.complex

theorem rule89_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule89.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rule89.body) rule89.result rule89.integrals := by
  refine L.reduction_near (derivative% rule89) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule89, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H5⟩ := hc
  replace hN := hN.mono fun v hv => hv.2
  obtain ⟨hn2, ⟨⟨H6, H7⟩, H8⟩⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn3 : a + c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : f + g * x ≠ 0 := by
    by_cases hg : g = 0
    · simpa [hg] using H2
    · exact fun h => E.quadratic f g 0 x
        (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
        (by simpa using hg) (by linear_combination 1 * h)
  have hn6 : f + g * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne H8 hn3)) ((L.root_ne H7 hn6))
  refine ⟨⟨hp1.1, ⟨H7, H8⟩, hn7⟩, ⟨⟨⟨⟨⟨hp1.1, H7⟩, H8⟩, mul_ne_zero (H1) (H5)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H5)⟩, fun _ => hn6, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 2) 2 ≠ 0 := (L.root_ne H8 hn3)
  have hx2 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne H7 hn6)
  have hs1 := L.root_sq _ H7
  have hs2 := L.root_sq _ H8
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(c * x ^ 2) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X2 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(c * x ^ 2) + X3 ^ 2) + c * x ^ 2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule89_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" rule89.conditions rule89.body rule89.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule89, Conds, CondVal, Dom, val, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "c" = c at *
  have h0 := hc.2.2.1
  by_cases h2 : c = 0
  · exact .of_forall fun y => by simp_all
  · exact (eventually_ne_zero_quadratic a 0 h2 x).mono fun y h => by simpa using h

theorem rule89_v2fractional_real : CRule.HoldsFX rule89.heads rule89 .real :=
  ⟨by simp [Supported, rule89.heads], fun E _ => ⟨rule89_isolated (NearLaws.realWith E),
    (rule89_reduction (Laws.realWith E) (.realWith E)).away_one _⟩⟩

theorem rule89_v2fractional_complex : CRule.HoldsFX rule89.heads rule89 .complex :=
  ⟨by simp [Supported, rule89.heads], fun E _ => ⟨rule89_isolated (NearLaws.complexWith E),
    (rule89_reduction (Laws.complexWith E) (.complexWith E)).away_one _⟩⟩

theorem rule114_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule114.conditions rule114.body rule114.result rule114.integrals := by
  refine L.reduction (derivative% rule114) rfl (by decide) fun env hc x hF => ?_
  simp only [rule114, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hp2 := L.int_pow (v := g) (e := (k1 : 𝕜)) (r := g ^ k1) k1 (H3)
      (by push_cast; ring) (rfl)
  have hz1 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e * x)⁻¹ := hz1
  have hp3 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜) + -1 * 1) (r := P.pow (d + e * x) m * ((d + e * x) ^ k1 * (d + e * x)⁻¹)) 1 (k1 - 1) H5 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz2 : e ^ (k1 - 1) = e ^ k1 * e⁻¹ := zpow_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := e) (e := (k1 : 𝕜) + -1 * 1) (r := e ^ k1 * e⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz2)
  have hp6 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H2)
      (by push_cast; ring) (rfl)
  have hz3 : (d + e * x) ^ (k1 - 2) = (d + e * x) ^ k1 * ((d + e * x) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (d + e * x) ^ (k1 - 2) = (d + e * x) ^ k1 * ((d + e * x) ^ 2)⁻¹ := hz3
  have hp7 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜) + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ k1 * ((d + e * x) ^ 2)⁻¹)) 1 (k1 - 2) H5 rfl
      (by push_cast; ring) (by rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp8 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp9 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e * x) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (rfl)
  have hp10 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜) + -1 * 2) (r := (d + e * x) ^ k1 * ((d + e * x) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, and_true]
  refine ⟨⟨⟨H5, H7⟩, ⟨⟨hp6.1, hp1.1⟩, hp2.1, hp9.1⟩, hp2.1, hp10.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩, hp5.1, mul_ne_zero (mul_ne_zero (H4) (mul_ne_zero ((zpow_ne_zero k1 H2)) (inv_ne_zero (H2)))) (H1)⟩, hp6.1, mul_ne_zero (mul_ne_zero (H4) ((zpow_ne_zero k1 H2))) (H1)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize (f + g * x) ^ k1 = X3 at *
  generalize g ^ k1 = X4 at *
  generalize (d + e * x) ^ k1 = X5 at *
  generalize e ^ k1 = X6 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + (k1 : 𝕜) + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule114_fractional_real : rule114.HoldsF .real := rule114_reduction Laws.real

theorem rule114_fractional_complex : rule114.HoldsF .complex := rule114_reduction Laws.complex

theorem rule13_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.reduction (derivative% rule13) rfl (by decide) fun env hc x hF => ?_
  simp only [rule13, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.int_pow (v := a + c * x ^ 2) (e := (k1 : 𝕜)) (r := (a + c * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H4)
      (by push_cast; ring) (rfl)
  have hz1 : (d + e * x) ^ (2 * k1) = ((d + e * x) ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H5) 2 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (d + e * x) ^ (2 * k1) = ((d + e * x) ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := d + e * x) (e := m + 2 * (k1 : 𝕜)) (r := P.pow (d + e * x) m * ((d + e * x) ^ k1) ^ 2) 1 (2 * k1) H5 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz2 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_shift (n := k1) H2 2 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := e) (e := 2 * (k1 : 𝕜)) (r := (e ^ k1) ^ 2) (2 * k1) (H2)
      (by push_cast; ring) (hz2)
  have hz3 : (d + e * x) ^ (2 * k1 - 1) = ((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H5) 2 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (d + e * x) ^ (2 * k1 - 1) = ((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹ := hz3
  have hp6 := L.shift (v := d + e * x) (e := m + 2 * (k1 : 𝕜) + -1) (r := P.pow (d + e * x) m * (((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹)) 1 (2 * k1 - 1) H5 rfl
      (by push_cast; ring) (by rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp8 := L.int_pow (v := d + e * x) (e := 2 * (k1 : 𝕜)) (r := ((d + e * x) ^ k1) ^ 2) (2 * k1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz1)
  have hp9 := L.int_pow (v := d + e * x) (e := 2 * (k1 : 𝕜) + -1 * 1) (r := ((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹) (2 * k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, and_true]
  refine ⟨⟨⟨H5, H6⟩, ⟨⟨hp5.1, hp1.1⟩, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩, hp5.1, mul_ne_zero (mul_ne_zero (H3) (pow_ne_zero _ ((zpow_ne_zero k1 H2)))) (H1)⟩, hp5.1, mul_ne_zero (mul_ne_zero (H3) (pow_ne_zero _ ((zpow_ne_zero k1 H2)))) (H1)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize (a + c * x ^ 2) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize (d + e * x) ^ k1 = X5 at *
  generalize e ^ k1 = X6 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + n + 2 * (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule13_fractional_real : rule13.HoldsF .real := rule13_reduction Laws.real

theorem rule13_fractional_complex : rule13.HoldsF .complex := rule13_reduction Laws.complex

theorem rule19_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  refine L.reduction (derivative% rule19) rfl (by decide) fun env hc x hF => ?_
  simp only [rule19, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  exact ⟨⟨H1, H2⟩, H3⟩

theorem rule19_fractional_real : rule19.HoldsF .real := rule19_reduction Laws.real

theorem rule19_fractional_complex : rule19.HoldsF .complex := rule19_reduction Laws.complex

theorem rule24_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule24.conditions rule24.body rule24.result rule24.integrals := by
  refine L.reduction (derivative% rule24) rfl (by decide) fun env hc x hF => ?_
  simp only [rule24, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  refine ⟨⟨⟨H1, H2⟩, H3⟩, ?_⟩
  ring

theorem rule24_fractional_real : rule24.HoldsF .real := rule24_reduction Laws.real

theorem rule24_fractional_complex : rule24.HoldsF .complex := rule24_reduction Laws.complex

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
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, H3⟩ := hc
  have hp1 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨hp1.1, ⟨⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)) (H3)⟩, hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)) (H3)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)) (H3)⟩, ?_⟩
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule38_fractional_real : rule38.HoldsF .real := rule38_reduction Laws.real

theorem rule38_fractional_complex : rule38.HoldsF .complex := rule38_reduction Laws.complex

theorem rule75_reduction [CharZero 𝕜] (L : Laws I P) (S : HalfShift I P) :
    AntiderivRecHoldsF I P "x" rule75.conditions rule75.body rule75.result rule75.integrals := by
  refine L.reduction (derivative% rule75) rfl (by decide) fun env hc x hF => ?_
  simp only [rule75, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  obtain ⟨hr1, hp2⟩ := S (a + c * x ^ 2) p (by simpa using hc) H3
  have hv : a + c * x ^ 2 ≠ 0 := L.pow.ne_zero _ _ H3
  simp only [hp2.2, and_true]
  refine ⟨⟨⟨hr1, (L.root_ne hr1 hv)⟩, ⟨H1, H2⟩, hp2.1⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 2) 2 ≠ 0 := L.root_ne hr1 hv
  field_simp

theorem rule75_fractional_real : rule75.HoldsF .real := rule75_reduction Laws.real .real

theorem rule75_fractional_complex : rule75.HoldsF .complex := rule75_reduction Laws.complex .complex

theorem rule84_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule84.conditions rule84.body rule84.result rule84.integrals := by
  refine L.reduction (derivative% rule84) rfl (by decide) fun env hc x hF => ?_
  simp only [rule84, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hp2 := L.int_pow (v := g) (e := (k1 : 𝕜)) (r := g ^ k1) k1 (H3)
      (by push_cast; ring) (rfl)
  have hz1 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e * x)⁻¹ := hz1
  have hp3 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜) + -1 * 1) (r := P.pow (d + e * x) m * ((d + e * x) ^ k1 * (d + e * x)⁻¹)) 1 (k1 - 1) H5 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz2 : e ^ (k1 - 1) = e ^ k1 * e⁻¹ := zpow_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := e) (e := (k1 : 𝕜) + -1 * 1) (r := e ^ k1 * e⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz2)
  have hp6 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H2)
      (by push_cast; ring) (rfl)
  have hz3 : (d + e * x) ^ (k1 - 2) = (d + e * x) ^ k1 * ((d + e * x) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (d + e * x) ^ (k1 - 2) = (d + e * x) ^ k1 * ((d + e * x) ^ 2)⁻¹ := hz3
  have hp7 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜) + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ k1 * ((d + e * x) ^ 2)⁻¹)) 1 (k1 - 2) H5 rfl
      (by push_cast; ring) (by rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp8 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp9 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e * x) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (rfl)
  have hp10 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜) + -1 * 2) (r := (d + e * x) ^ k1 * ((d + e * x) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, and_true]
  refine ⟨⟨⟨H5, H7⟩, ⟨⟨hp6.1, hp1.1⟩, hp2.1, hp9.1⟩, hp2.1, hp10.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩, hp5.1, mul_ne_zero (mul_ne_zero (H4) (mul_ne_zero ((zpow_ne_zero k1 H2)) (inv_ne_zero (H2)))) (H1)⟩, hp6.1, mul_ne_zero (mul_ne_zero (H4) ((zpow_ne_zero k1 H2))) (H1)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize (f + g * x) ^ k1 = X3 at *
  generalize g ^ k1 = X4 at *
  generalize (d + e * x) ^ k1 = X5 at *
  generalize e ^ k1 = X6 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + (k1 : 𝕜) + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule84_fractional_real : rule84.HoldsF .real := rule84_reduction Laws.real

theorem rule84_fractional_complex : rule84.HoldsF .complex := rule84_reduction Laws.complex

theorem rule105_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule105.conditions rule105.body rule105.result rule105.integrals := by
  refine L.reduction_near (derivative% rule105) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule105, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hn1 := L.of_root_ne H6 H7
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn3 : f + g * x ≠ 0 := by
    by_cases hg : g = 0
    · simpa [hg] using H1
    · exact fun h => E.quadratic f g 0 x
        (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
        (by simpa using hg) (by linear_combination 1 * h)
  have hn4 : f + g * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (H7) ((L.root_ne H5 hn4))
  refine ⟨⟨hp3.1, ⟨H5, H6⟩, hn5⟩, ⟨⟨⟨⟨⟨hp1.1, H5⟩, H6⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩, fun _ => hn4, fun _ => hn1⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne H5 hn4)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(c * x ^ 2) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X2 ^ 2) + g * x = D2 at *
  generalize eD3 : (-(c * x ^ 2) + X3 ^ 2) + c * x ^ 2 = D3 at *
  generalize eD4 : 2 * m + 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rule105_fractional_real : rule105.HoldsF .real := rule105_reduction Laws.real .real

theorem rule105_fractional_complex : rule105.HoldsF .complex := rule105_reduction Laws.complex .complex

theorem rule52_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule52.conditions rule52.body rule52.result rule52.integrals := by
  refine L.reduction (derivative% rule52) rfl (by decide) fun env hc x hF => ?_
  simp only [rule52, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c * x ^ 2) p) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : (m + 1) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show (m + 1) * (c * d ^ 2 + a * e ^ 2) = (m + 1) * (a * e ^ 2 + c * d ^ 2) by ring]
    exact mul_ne_zero (hn1) (H2)
  refine ⟨⟨hp1.1, H4⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn4 : c * d ^ 2 + a * e ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + a * e ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule52_fractional_real : rule52.HoldsF .real := rule52_reduction Laws.real

theorem rule52_fractional_complex : rule52.HoldsF .complex := rule52_reduction Laws.complex

theorem rule109_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule109.conditions rule109.body rule109.result rule109.integrals := by
  refine L.reduction (derivative% rule109) rfl (by decide) fun env hc x hF => ?_
  simp only [rule109, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : c * d ^ 2 + a * e ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, H4⟩, hp1.1, H3⟩, ⟨hn1, hn1⟩, ?_⟩
  have hx1 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : c * d ^ 2 + a * e ^ 2 = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule109_fractional_real : rule109.HoldsF .real := rule109_reduction Laws.real

theorem rule109_fractional_complex : rule109.HoldsF .complex := rule109_reduction Laws.complex

theorem rule17_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  refine L.reduction (derivative% rule17) rfl (by decide) fun env hc x hF => ?_
  simp only [rule17, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : (m + 1) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show (m + 1) * (c * d ^ 2 + a * e ^ 2) = (m + 1) * (a * e ^ 2 + c * d ^ 2) by ring]
    exact mul_ne_zero (H1) (H2)
  have hn2 : c * d ^ 2 + a * e ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  refine ⟨⟨hp1.1, H4⟩, ⟨⟨hp1.1, hn1⟩, hn2⟩, ?_⟩
  generalize P.pow (d + e * x) m = X1 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + a * e ^ 2 = D2 at *
  generalize eD3 : a + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule17_fractional_real : rule17.HoldsF .real := rule17_reduction Laws.real

theorem rule17_fractional_complex : rule17.HoldsF .complex := rule17_reduction Laws.complex

theorem rule93_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule93.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rule93.body) rule93.result rule93.integrals := by
  refine L.reduction_near (derivative% rule93) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule93, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "f" = f, env "g" = g at *
  obtain ⟨H1, H3, H4⟩ := hc
  replace hN := hN.mono fun v hv => hv.2
  obtain ⟨hn3, ⟨⟨H5, H6⟩, H7, H8⟩⟩ := hF
  have hn1 := L.of_root_ne H7 H8
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn4 : a + c * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne H6 hn4)) (H8)
  have hn6 : d * g - e * f ≠ 0 := fun h => H4 (by linear_combination h)
  have hn7 : (m + 1) * (e * f + -1 * d * g) ≠ 0 := by
    rw [show (m + 1) * (e * f + -1 * d * g) = (-1) * (m + 1) * (d * g - e * f) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn6)
  have hn8 : 2 * (m + 1) * (e * f + -1 * d * g) ≠ 0 := by
    rw [show 2 * (m + 1) * (e * f + -1 * d * g) = (-2) * (m + 1) * (d * g - e * f) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn6)
  refine ⟨⟨hp1.1, ⟨H7, H6⟩, hn5⟩, ⟨⟨⟨⟨⟨hp1.1, H7⟩, H6⟩, hn7⟩, hn8⟩, fun _ => hn1, fun _ => hn4⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 2) 2 ≠ 0 := (L.root_ne H6 hn4)
  have hn9 : e * f + -1 * d * g ≠ 0 := fun h => hn6 (by linear_combination -h)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (a + c * x ^ 2) 2 = X2 at *
  generalize I.root (f + g * x) 2 = X3 at *
  obtain rfl : a = -(c * x ^ 2) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X3 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(c * x ^ 2) + X2 ^ 2) + c * x ^ 2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  generalize eD4 : e * (-(g * x) + X3 ^ 2) + -1 * d * g = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rule93_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" rule93.conditions rule93.body rule93.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule93, Conds, CondVal, Dom, val, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "c" = c at *
  have h0 := hc.1
  by_cases h2 : c = 0
  · exact .of_forall fun y => by simp_all
  · exact (eventually_ne_zero_quadratic a 0 h2 x).mono fun y h => by simpa using h

theorem rule93_v2fractional_real : CRule.HoldsFX rule93.heads rule93 .real :=
  ⟨by simp [Supported, rule93.heads], fun E _ => ⟨rule93_isolated (NearLaws.realWith E),
    (rule93_reduction (Laws.realWith E) (.realWith E)).away_one _⟩⟩

theorem rule93_v2fractional_complex : CRule.HoldsFX rule93.heads rule93 .complex :=
  ⟨by simp [Supported, rule93.heads], fun E _ => ⟨rule93_isolated (NearLaws.complexWith E),
    (rule93_reduction (Laws.complexWith E) (.complexWith E)).away_one _⟩⟩

theorem rule103_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule103.conditions rule103.body rule103.result rule103.integrals := by
  refine L.reduction (derivative% rule103) rfl (by decide) fun env hc x hF => ?_
  simp only [rule103, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  have H1 := hc
  obtain ⟨⟨⟨H2, H3⟩, H4⟩, H5⟩ := hF
  replace H3 := H3.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H3 (by push_cast; ring)
  have hp1 := L.half_pow (v := e + f * x) (e := 3 * 2⁻¹) (r := I.root (e + f * x) 2 * (e + f * x)) 1 H3
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H5 ⊢
  have hn1 : I.root (a + b * x ^ 2) 2 ≠ 0 := fun h => H5 (by linear_combination (I.root (c + d * x) 2 * I.root (e + f * x) 2 * (e + f * x)) * h)
  have hn2 : I.root (c + d * x) 2 ≠ 0 := fun h => H5 (by linear_combination (I.root (a + b * x ^ 2) 2 * I.root (e + f * x) 2 * (e + f * x)) * h)
  have hn3 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (a + b * x ^ 2) 2 = I.root (a + b * x ^ 2) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn2)) ((L.root_ne hr1 (L.pow.ne_zero _ _ H3)))
  have hn4 : I.root (e + f * x) 2 * (e + f * x) * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (e + f * x) 2 * (e + f * x) * I.root (a + b * x ^ 2) 2 = I.root (a + b * x ^ 2) 2 * I.root (e + f * x) 2 * (e + f * x) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) ((L.root_ne hr1 (L.pow.ne_zero _ _ H3)))) ((L.pow.ne_zero _ _ H3))
  have hn5 : c * f - d * e ≠ 0 := fun h => H1 (by linear_combination h)
  have hn6 : d * e + -1 * c * f ≠ 0 := fun h => hn5 (by linear_combination -h)
  refine ⟨⟨⟨⟨⟨H2, hr1⟩, H4⟩, hn3⟩, H2, ⟨Or.inr hp1.1, H4⟩, hn4⟩, ⟨hn6, hn6⟩, ?_⟩
  have hx1 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H3))
  have hx2 : e + f * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H2
  generalize I.root (e + f * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (a + b * x ^ 2) 2 = X3 at *
  obtain rfl : e = -(f * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : d * (-(f * x) + X1 ^ 2) + -1 * (-(d * x) + X2 ^ 2) * f = D1 at *
  generalize eD2 : (-(f * x) + X1 ^ 2) + f * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule103_fractional_real : rule103.HoldsF .real := rule103_reduction Laws.real

theorem rule103_fractional_complex : rule103.HoldsF .complex := rule103_reduction Laws.complex

theorem rule107_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule107.conditions rule107.body rule107.result rule107.integrals := by
  refine L.reduction_near (derivative% rule107) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule107, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hn1 := L.of_root_ne H6 H7
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn3 : f + g * x ≠ 0 := by
    by_cases hg : g = 0
    · simpa [hg] using H1
    · exact fun h => E.quadratic f g 0 x
        (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
        (by simpa using hg) (by linear_combination 1 * h)
  have hn4 : f + g * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (H7) ((L.root_ne H5 hn4))
  have hn6 : (m + 1) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show (m + 1) * (c * d ^ 2 + a * e ^ 2) = (m + 1) * (a * e ^ 2 + c * d ^ 2) by ring]
    exact mul_ne_zero (H2) (H3)
  have hn7 : 2 * (m + 1) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show 2 * (m + 1) * (c * d ^ 2 + a * e ^ 2) = 2 * (m + 1) * (a * e ^ 2 + c * d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)
  refine ⟨⟨hp1.1, ⟨H5, H6⟩, hn5⟩, ⟨⟨⟨⟨⟨hp1.1, H5⟩, H6⟩, hn6⟩, hn7⟩, fun _ => hn4, fun _ => hn1⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne H5 hn4)
  have hn8 : c * d ^ 2 + a * e ^ 2 ≠ 0 := fun h => H3 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(c * x ^ 2) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X2 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(c * x ^ 2) + X3 ^ 2) + c * x ^ 2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  generalize eD4 : c * d ^ 2 + (-(c * x ^ 2) + X3 ^ 2) * e ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rule107_fractional_real : rule107.HoldsF .real := rule107_reduction Laws.real .real

theorem rule107_fractional_complex : rule107.HoldsF .complex := rule107_reduction Laws.complex .complex

theorem rule22_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule22.conditions rule22.body rule22.result rule22.integrals := by
  refine L.reduction (derivative% rule22) rfl (by decide) fun env hc x hF => ?_
  simp only [rule22, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : c * f ^ 2 + a * g ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H3⟩, ⟨hp1.1, hp2.1⟩, H4⟩, ⟨hn1, hn1⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize eD1 : c * f ^ 2 + a * g ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : a + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule22_fractional_real : rule22.HoldsF .real := rule22_reduction Laws.real

theorem rule22_fractional_complex : rule22.HoldsF .complex := rule22_reduction Laws.complex

theorem rule88_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule88.conditions rule88.body rule88.result rule88.integrals := by
  refine L.reduction (derivative% rule88) rfl (by decide) fun env hc x hF => ?_
  simp only [rule88, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := a + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : d + e * x ≠ 0 := fun h => H4 (by linear_combination (f + g * x) * h)
  have hn2 : d + e * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : f + g * x ≠ 0 := fun h => H4 (by linear_combination (d + e * x) * h)
  have hn4 : f + g * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : d * g - e * f ≠ 0 := fun h => H2 (by linear_combination h)
  have hn6 : e * (e * f + -1 * d * g) ≠ 0 := by
    rw [show e * (e * f + -1 * d * g) = (-1) * e * (d * g - e * f) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn5)
  refine ⟨⟨⟨hp1.1, hn2⟩, hp1.1, hn4⟩, ⟨hn6, hn6⟩, ?_⟩
  have hn7 : e * f + -1 * d * g ≠ 0 := fun h => hn5 (by linear_combination -h)
  have hx1 : a + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize eD1 : e * f + -1 * d * g = D1 at *
  generalize eD2 : a + c * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  generalize eD4 : f + g * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rule88_fractional_real : rule88.HoldsF .real := rule88_reduction Laws.real

theorem rule88_fractional_complex : rule88.HoldsF .complex := rule88_reduction Laws.complex

theorem rule104_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule104.conditions rule104.body rule104.result rule104.integrals := by
  refine L.reduction (derivative% rule104) rfl (by decide) fun env hc x hF => ?_
  simp only [rule104, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : d * g - e * f ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : (m + 1) * (e * f + -1 * d * g) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show (m + 1) * (e * f + -1 * d * g) * (c * d ^ 2 + a * e ^ 2) = (-1) * (d * g - e * f) * (m + 1) * (a * e ^ 2 + c * d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H2)) (H3)
  have hn3 : 2 * (m + 1) * (e * f + -1 * d * g) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show 2 * (m + 1) * (e * f + -1 * d * g) * (c * d ^ 2 + a * e ^ 2) = (-2) * (d * g - e * f) * (m + 1) * (a * e ^ 2 + c * d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H2)) (H3)
  have hn4 : I.root (f + g * x) 2 ≠ 0 := fun h => H7 (by linear_combination I.root (a + c * x ^ 2) 2 * h)
  have hn5 := L.of_root_ne H5 hn4
  have hn6 : f + g * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (a + c * x ^ 2) 2 ≠ 0 := fun h => H7 (by linear_combination I.root (f + g * x) 2 * h)
  have hn8 := L.of_root_ne H6 hn7
  have hn9 : a + c * x ^ 2 ≠ 0 := fun h => hn8 (by linear_combination h)
  refine ⟨⟨hp1.1, ⟨H5, H6⟩, H7⟩, ⟨⟨⟨⟨⟨hp1.1, H5⟩, H6⟩, hn2⟩, hn3⟩, fun _ => hn6, fun _ => hn9⟩, ?_⟩
  have hn10 : e * f + -1 * d * g ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn11 : c * d ^ 2 + a * e ^ 2 ≠ 0 := fun h => H3 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(c * x ^ 2) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X2 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(c * x ^ 2) + X3 ^ 2) + c * x ^ 2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  generalize eD4 : e * (-(g * x) + X2 ^ 2) + -1 * d * g = D4 at *
  generalize eD5 : c * d ^ 2 + (-(c * x ^ 2) + X3 ^ 2) * e ^ 2 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  ring

theorem rule104_fractional_real : rule104.HoldsF .real := rule104_reduction Laws.real

theorem rule104_fractional_complex : rule104.HoldsF .complex := rule104_reduction Laws.complex

theorem rule108_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule108.conditions rule108.body rule108.result rule108.integrals := by
  refine L.reduction (derivative% rule108) rfl (by decide) fun env hc x hF => ?_
  simp only [rule108, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : d * g - e * f ≠ 0 := fun h => H2 (by linear_combination h)
  have hn2 : e * (e * f + -1 * d * g) ≠ 0 := by
    rw [show e * (e * f + -1 * d * g) = (-1) * e * (d * g - e * f) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn1)
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, H5⟩, H3, hp2.1⟩, ⟨hn2, hn2⟩, ?_⟩
  have hn3 : e * f + -1 * d * g ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hx1 : a + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : e * f + -1 * d * g = D1 at *
  generalize eD2 : a + c * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule108_fractional_real : rule108.HoldsF .real := rule108_reduction Laws.real

theorem rule108_fractional_complex : rule108.HoldsF .complex := rule108_reduction Laws.complex

end

end OSR.Rubi.S1_1_2_9
