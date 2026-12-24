module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_1_4List.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi.S1_2_1_4List

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule16_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule16.conditions listRule16.body listRule16.result listRule16.integrals := by
  refine L.reduction (derivative% listRule16) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule16, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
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

theorem listRule16_fractional_real : listRule16.HoldsF .real := (listRule16_reduction Laws.real).noIntegrals

theorem listRule16_fractional_complex : listRule16.HoldsF .complex := (listRule16_reduction Laws.complex).noIntegrals

theorem listRule17_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule17.conditions listRule17.body listRule17.result listRule17.integrals := by
  refine L.reduction (derivative% listRule17) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule17, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, hq3, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain rfl : n = -p - 2 := by linear_combination -hq3
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := (-p - 2) + 1) (r := P.pow (f + g * x) (-p - 2) * (f + g * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := f + g * x) (e := (-p - 2) + 1 + -1) (r := P.pow (f + g * x) (-p - 2)) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn2 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * ((-d + e * x) * (d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : c * ((-p - 2) + 1) * (e * f + d * g) ≠ 0 := by
    rw [show c * ((-p - 2) + 1) * (e * f + d * g) = (-1) * (d * g + e * f) * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn2)) (H3)
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn4 : (-p - 2) + 1 ≠ 0 := fun h => H3 (by linear_combination -h)
  have hn5 : e * f + d * g ≠ 0 := fun h => H2 (by linear_combination h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
  generalize P.pow (f + g * x) (-p - 2) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-p - 2) + 1 = D2 at *
  generalize eD3 : e * f + d * g = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem listRule17_fractional_real : listRule17.HoldsF .real := (listRule17_reduction Laws.real).noIntegrals

theorem listRule17_fractional_complex : listRule17.HoldsF .complex := (listRule17_reduction Laws.complex).noIntegrals

theorem listRule33_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule33.conditions listRule33.body listRule33.result listRule33.integrals := by
  refine L.reduction (derivative% listRule33) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule33, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, hq3, H1, H2, H3, H4⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = 1 - p := by linear_combination hq2
  have hn2 : d ≠ 0 := fun h => H4 (by
    rw [show -(c * d ^ 2) / e ^ 2 = d * (-(c * d) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : (-1) * 2 * d * g ≠ 0 := by
    rw [show (-1) * 2 * d * g = (-2) * d * g by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H3)
  obtain rfl : n = (d * g * p + 3 * d * g - e * f * p - e * f) / ((-1) * 2 * d * g) := (eq_div_iff (hn3)).2 (by linear_combination hq3)
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (1 - p) + -1 * 2) (r := P.pow (d + e * x) (1 - p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := (d * g * p + 3 * d * g - e * f * p - e * f) / ((-1) * 2 * d * g) + 1) (r := P.pow (f + g * x) ((d * g * p + 3 * d * g - e * f * p - e * f) / ((-1) * 2 * d * g)) * (f + g * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := (1 - p) + -1 * 2 + -1) (r := P.pow (d + e * x) (1 - p) * ((d + e * x) ^ 3)⁻¹) 1 (-3) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := f + g * x) (e := (d * g * p + 3 * d * g - e * f * p - e * f) / ((-1) * 2 * d * g) + 1 + -1) (r := P.pow (f + g * x) ((d * g * p + 3 * d * g - e * f * p - e * f) / ((-1) * 2 * d * g))) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn4 : d * g + e * f ≠ 0 := fun h => H1 (by
    rw [show (d * g * p + 3 * d * g - e * f * p - e * f) / ((-1) * 2 * d * g) + p + 2 = (d * g + e * f) * ((p + 1) / (2 * d * g)) by (field_simp <;> ring), h, zero_mul])
  have hn5 : c ≠ 0 := fun h => H4 (by
    rw [show -(c * d ^ 2) / e ^ 2 = c * (-d ^ 2 / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn6 : p + 1 ≠ 0 := fun h => H1 (by
    rw [show (d * g * p + 3 * d * g - e * f * p - e * f) / ((-1) * 2 * d * g) + p + 2 = (p + 1) * ((d * g + e * f) / (2 * d * g)) by (field_simp <;> ring), h, zero_mul])
  have hn7 : c * g * ((d * g * p + 3 * d * g - e * f * p - e * f) / ((-1) * 2 * d * g) + p + 2) ≠ 0 := by
    rw [show c * g * ((d * g * p + 3 * d * g - e * f * p - e * f) / ((-1) * 2 * d * g) + p + 2) = ((d * g + e * f) * c * (p + 1)) / (2 * d) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (hn4) (hn5)) (hn6)) (mul_ne_zero (by norm_num) (hn2))
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn7⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) (1 - p) = X2 at *
  generalize P.pow (f + g * x) ((d * g * p + 3 * d * g - e * f * p - e * f) / ((-1) * 2 * d * g)) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (d * g * p + 3 * d * g - e * f * p - e * f) / ((-1) * 2 * d * g) + p + 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem listRule33_fractional_real : listRule33.HoldsF .real := (listRule33_reduction Laws.real).noIntegrals

theorem listRule33_fractional_complex : listRule33.HoldsF .complex := (listRule33_reduction Laws.complex).noIntegrals

theorem listRule61_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule61.conditions listRule61.body listRule61.result listRule61.integrals := by
  refine L.reduction (derivative% listRule61) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule61, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨k1, hi1⟩ := hc
  obtain rfl : m = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨H1, H2, H3⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H1 (by push_cast; ring)
  have hz1 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H1) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e * x)⁻¹ := hz1
  have hp1 := L.half_pow (v := d + e * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (d + e * x) 2 * ((d + e * x) ^ k1 * (d + e * x)⁻¹)) (k1 - 1) H1
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (d + e * x) ^ k1) k1 ((L.pow.ne_zero _ _ H1))
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.root (f + g * x) 2 ≠ 0 := fun h => H3 (by linear_combination (a + b * x + c * x ^ 2) * h)
  have hn2 : I.root (d + e * x) 2 * I.root (f + g * x) 2 ≠ 0 := by
    rw [show I.root (d + e * x) 2 * I.root (f + g * x) 2 = I.root (d + e * x) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H1))) (hn1)
  have hn3 : a + b * x + c * x ^ 2 ≠ 0 := fun h => H3 (by linear_combination I.root (f + g * x) 2 * h)
  have hn4 : a + b * x + c * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨hr1, H2⟩, hn2⟩, hp2.1, hn4⟩, ?_⟩
  have hx1 : I.root (d + e * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H1))
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H1)
  have hs1 := L.root_sq _ hr1
  generalize I.root (d + e * x) 2 = X1 at *
  generalize (d + e * x) ^ k1 = X2 at *
  generalize I.root (f + g * x) 2 = X3 at *
  obtain rfl : d = -(e * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : (-(e * x) + X1 ^ 2) + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule61_fractional_real : listRule61.HoldsF .real := listRule61_reduction Laws.real

theorem listRule61_fractional_complex : listRule61.HoldsF .complex := listRule61_reduction Laws.complex

theorem listRule62_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule62.conditions listRule62.body listRule62.result listRule62.integrals := by
  refine L.reduction (derivative% listRule62) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule62, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨k1, hi1⟩ := hc
  obtain rfl : m = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨H1, H2, H3⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H1 (by push_cast; ring)
  have hz1 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H1) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e * x)⁻¹ := hz1
  have hp1 := L.half_pow (v := d + e * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (d + e * x) 2 * ((d + e * x) ^ k1 * (d + e * x)⁻¹)) (k1 - 1) H1
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (d + e * x) ^ k1) k1 ((L.pow.ne_zero _ _ H1))
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.root (f + g * x) 2 ≠ 0 := fun h => H3 (by linear_combination (a + c * x ^ 2) * h)
  have hn2 : I.root (d + e * x) 2 * I.root (f + g * x) 2 ≠ 0 := by
    rw [show I.root (d + e * x) 2 * I.root (f + g * x) 2 = I.root (d + e * x) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H1))) (hn1)
  have hn3 : a + c * x ^ 2 ≠ 0 := fun h => H3 (by linear_combination I.root (f + g * x) 2 * h)
  have hn4 : a + c * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨hr1, H2⟩, hn2⟩, hp2.1, hn4⟩, ?_⟩
  have hx1 : I.root (d + e * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H1))
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H1)
  have hs1 := L.root_sq _ hr1
  generalize I.root (d + e * x) 2 = X1 at *
  generalize (d + e * x) ^ k1 = X2 at *
  generalize I.root (f + g * x) 2 = X3 at *
  obtain rfl : d = -(e * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + c * x ^ 2 = D1 at *
  generalize eD2 : (-(e * x) + X1 ^ 2) + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule62_fractional_real : listRule62.HoldsF .real := listRule62_reduction Laws.real

theorem listRule62_fractional_complex : listRule62.HoldsF .complex := listRule62_reduction Laws.complex

theorem listRule102_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule102.conditions listRule102.body listRule102.result listRule102.integrals := by
  refine L.reduction (derivative% listRule102) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule102, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨k1, hi1⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨H1, H2, H3⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H1 (by push_cast; ring)
  have hz1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H1) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g * x)⁻¹ := hz1
  have hp1 := L.half_pow (v := f + g * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (f + g * x) 2 * ((f + g * x) ^ k1 * (f + g * x)⁻¹)) (k1 - 1) H1
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (f + g * x) ^ k1) k1 ((L.pow.ne_zero _ _ H1))
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := fun h => H3 (by linear_combination (d + e * x) * h)
  have hn2 : I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (hn1) ((L.root_ne hr1 (L.pow.ne_zero _ _ H1)))
  have hn3 : d + e * x ≠ 0 := fun h => H3 (by linear_combination I.root (a + b * x + c * x ^ 2) 2 * h)
  have hn4 : d + e * x ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨hr1, H2⟩, hn2⟩, hp2.1, hn4⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H1))
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H1)
  have hs1 := L.root_sq _ hr1
  generalize I.root (f + g * x) 2 = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X1 ^ 2) + g * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule102_fractional_real : listRule102.HoldsF .real := listRule102_reduction Laws.real

theorem listRule102_fractional_complex : listRule102.HoldsF .complex := listRule102_reduction Laws.complex

theorem listRule103_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule103.conditions listRule103.body listRule103.result listRule103.integrals := by
  refine L.reduction (derivative% listRule103) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule103, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨k1, hi1⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨H1, H2, H3⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H1 (by push_cast; ring)
  have hz1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H1) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g * x)⁻¹ := hz1
  have hp1 := L.half_pow (v := f + g * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (f + g * x) 2 * ((f + g * x) ^ k1 * (f + g * x)⁻¹)) (k1 - 1) H1
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (f + g * x) ^ k1) k1 ((L.pow.ne_zero _ _ H1))
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.root (a + c * x ^ 2) 2 ≠ 0 := fun h => H3 (by linear_combination (d + e * x) * h)
  have hn2 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (hn1) ((L.root_ne hr1 (L.pow.ne_zero _ _ H1)))
  have hn3 : d + e * x ≠ 0 := fun h => H3 (by linear_combination I.root (a + c * x ^ 2) 2 * h)
  have hn4 : d + e * x ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨hr1, H2⟩, hn2⟩, hp2.1, hn4⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H1))
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H1)
  have hs1 := L.root_sq _ hr1
  generalize I.root (f + g * x) 2 = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X1 ^ 2) + g * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule103_fractional_real : listRule103.HoldsF .real := listRule103_reduction Laws.real

theorem listRule103_fractional_complex : listRule103.HoldsF .complex := listRule103_reduction Laws.complex

theorem listRule11_old_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule11_old.conditions listRule11_old.body listRule11_old.result listRule11_old.integrals := by
  refine L.reduction (derivative% listRule11_old) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule11_old, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + -1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * ((-d + e * x) * (d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : 2 * (-(c * d ^ 2) / e ^ 2) * e * p * (d + e * x) ≠ 0 := by
    rw [show 2 * (-(c * d ^ 2) / e ^ 2) * e * p * (d + e * x) = ((-2) * c * p * d ^ 2 * (d + e * x)) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H3)) (pow_ne_zero _ H1)) (H6)) (H2)
  refine ⟨⟨hp4.1, H5⟩, ⟨⟨⟨H4, hp1.1⟩, hn3⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)) (H3)⟩, ?_⟩
  have hx1 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule11_old_fractional_real : listRule11_old.HoldsF .real := listRule11_old_reduction Laws.real

theorem listRule11_old_fractional_complex : listRule11_old.HoldsF .complex := listRule11_old_reduction Laws.complex

theorem listRule71_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" listRule71.conditions listRule71.body listRule71.result listRule71.integrals := by
  refine L.reduction_near (derivative% listRule71) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule71, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : 0 ^ 2 - 4 * a * c ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * c = (-4) * a * c by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)
  have hn2 : a + c * x ^ 2 ≠ 0 := fun h => E.quadratic a 0 c x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2) hn1 (by linear_combination 1 * h)
  have hn3 : a + c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : g ^ 2 - 4 * f * 0 ≠ 0 := by
    rw [show g ^ 2 - 4 * f * 0 = g ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn5 : f + g * x ≠ 0 := fun h => E.quadratic f g 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn4 (by linear_combination 1 * h)
  have hn6 : f + g * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne H8 hn3)) ((L.root_ne H7 hn6))
  refine ⟨⟨H6, ⟨H7, H8⟩, hn7⟩, ⟨⟨⟨⟨⟨hp1.1, H7⟩, H8⟩, mul_ne_zero (H1) (H5)⟩, mul_ne_zero (H1) (H5)⟩, fun _ => hn6, fun _ => hn3⟩, ?_⟩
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
  generalize eD3 : 2 * m + 5 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem listRule71_fractional_real : listRule71.HoldsF .real := listRule71_reduction Laws.real .real

theorem listRule71_fractional_complex : listRule71.HoldsF .complex := listRule71_reduction Laws.complex .complex

theorem listRule76_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" listRule76.conditions listRule76.body listRule76.result listRule76.integrals := by
  refine L.reduction_near (derivative% listRule76) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule76, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "f" = f, env "g" = g at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hn1 := L.of_root_ne H6 H7
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H2 (by linear_combination -1 * h)
  have hn3 : b ^ 2 - 4 * a * c ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : a + b * x + c * x ^ 2 ≠ 0 := fun h => E.quadratic a b c x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn3 (by linear_combination 1 * h)
  have hn5 : a + b * x + c * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne H5 hn5)) (H7)
  refine ⟨⟨hp1.1, ⟨H6, H5⟩, hn6⟩, ⟨⟨⟨⟨⟨hp1.1, H6⟩, H5⟩, mul_ne_zero (H3) (H1)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H1)⟩, fun _ => hn1, fun _ => hn5⟩, ?_⟩
  have hx1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := (L.root_ne H5 hn5)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X2 at *
  generalize I.root (f + g * x) 2 = X3 at *
  obtain rfl : a = -(b * x) - c * x ^ 2 + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X3 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(b * x) - c * x ^ 2 + X2 ^ 2) + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  generalize eD4 : e * (-(g * x) + X3 ^ 2) + -1 * d * g = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem listRule76_fractional_real : listRule76.HoldsF .real := listRule76_reduction Laws.real .real

theorem listRule76_fractional_complex : listRule76.HoldsF .complex := listRule76_reduction Laws.complex .complex

theorem listRule84_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule84.conditions listRule84.body listRule84.result listRule84.integrals := by
  refine L.reduction (derivative% listRule84) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule84, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c at *
  have H1 := hc
  obtain ⟨⟨⟨H2, H3⟩, H4⟩, H5⟩ := hF
  replace H2 := H2.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H2 (by push_cast; ring)
  have hp1 := L.half_pow (v := d + e * x) (e := 3 * 2⁻¹) (r := I.root (d + e * x) 2 * (d + e * x)) 1 H2
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H5 ⊢
  have hn1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := fun h => H5 (by linear_combination (I.root (d + e * x) 2 * I.root (f + g * x) 2 * (d + e * x)) * h)
  have hn2 : I.root (f + g * x) 2 ≠ 0 := fun h => H5 (by linear_combination (I.root (a + b * x + c * x ^ 2) 2 * I.root (d + e * x) 2 * (d + e * x)) * h)
  have hn3 : I.root (d + e * x) 2 * I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (d + e * x) 2 * I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (d + e * x) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) ((L.root_ne hr1 (L.pow.ne_zero _ _ H2)))) (hn2)
  have hn4 : I.root (d + e * x) 2 * (d + e * x) * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (d + e * x) 2 * (d + e * x) * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (d + e * x) 2 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) ((L.root_ne hr1 (L.pow.ne_zero _ _ H2)))) ((L.pow.ne_zero _ _ H2))
  refine ⟨⟨⟨⟨⟨hr1, H3⟩, H4⟩, hn3⟩, H3, ⟨Or.inr hp1.1, H4⟩, hn4⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : I.root (d + e * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H2))
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H3
  generalize I.root (d + e * x) 2 = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  obtain rfl : d = -(e * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : e * (-(g * x) + X2 ^ 2) + -1 * (-(e * x) + X1 ^ 2) * g = D1 at *
  generalize eD2 : (-(e * x) + X1 ^ 2) + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule84_fractional_real : listRule84.HoldsF .real := listRule84_reduction Laws.real

theorem listRule84_fractional_complex : listRule84.HoldsF .complex := listRule84_reduction Laws.complex

theorem listRule85_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule85.conditions listRule85.body listRule85.result listRule85.integrals := by
  refine L.reduction (derivative% listRule85) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule85, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  have H1 := hc
  obtain ⟨⟨⟨H2, H3⟩, H4⟩, H5⟩ := hF
  replace H2 := H2.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H2 (by push_cast; ring)
  have hp1 := L.half_pow (v := d + e * x) (e := 3 * 2⁻¹) (r := I.root (d + e * x) 2 * (d + e * x)) 1 H2
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H5 ⊢
  have hn1 : I.root (a + c * x ^ 2) 2 ≠ 0 := fun h => H5 (by linear_combination (I.root (d + e * x) 2 * I.root (f + g * x) 2 * (d + e * x)) * h)
  have hn2 : I.root (f + g * x) 2 ≠ 0 := fun h => H5 (by linear_combination (I.root (a + c * x ^ 2) 2 * I.root (d + e * x) 2 * (d + e * x)) * h)
  have hn3 : I.root (d + e * x) 2 * I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (d + e * x) 2 * I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (d + e * x) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) ((L.root_ne hr1 (L.pow.ne_zero _ _ H2)))) (hn2)
  have hn4 : I.root (d + e * x) 2 * (d + e * x) * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (d + e * x) 2 * (d + e * x) * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (d + e * x) 2 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) ((L.root_ne hr1 (L.pow.ne_zero _ _ H2)))) ((L.pow.ne_zero _ _ H2))
  refine ⟨⟨⟨⟨⟨hr1, H3⟩, H4⟩, hn3⟩, H3, ⟨Or.inr hp1.1, H4⟩, hn4⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : I.root (d + e * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H2))
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H3
  generalize I.root (d + e * x) 2 = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : d = -(e * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : e * (-(g * x) + X2 ^ 2) + -1 * (-(e * x) + X1 ^ 2) * g = D1 at *
  generalize eD2 : (-(e * x) + X1 ^ 2) + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule85_fractional_real : listRule85.HoldsF .real := listRule85_reduction Laws.real

theorem listRule85_fractional_complex : listRule85.HoldsF .complex := listRule85_reduction Laws.complex

theorem listRule86_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule86.conditions listRule86.body listRule86.result listRule86.integrals := by
  refine L.reduction (derivative% listRule86) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule86, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.root (f + g * x) 2 ≠ 0 := fun h => H7 (by linear_combination I.root (a + b * x + c * x ^ 2) 2 * h)
  have hn2 := L.of_root_ne H5 hn1
  have hn3 : f + g * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := fun h => H7 (by linear_combination I.root (f + g * x) 2 * h)
  have hn5 := L.of_root_ne H6 hn4
  have hn6 : a + b * x + c * x ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨hp1.1, ⟨H5, H6⟩, H7⟩, ⟨⟨⟨⟨⟨hp1.1, H5⟩, H6⟩, mul_ne_zero (mul_ne_zero (H3) (H1)) (H2)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H1)) (H2)⟩, fun _ => hn3, fun _ => hn6⟩, ?_⟩
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) - c * x ^ 2 + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X2 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(b * x) - c * x ^ 2 + X3 ^ 2) + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  generalize eD4 : e * (-(g * x) + X2 ^ 2) + -1 * d * g = D4 at *
  generalize eD5 : c * d ^ 2 + -1 * b * d * e + (-(b * x) - c * x ^ 2 + X3 ^ 2) * e ^ 2 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  ring

theorem listRule86_fractional_real : listRule86.HoldsF .real := listRule86_reduction Laws.real

theorem listRule86_fractional_complex : listRule86.HoldsF .complex := listRule86_reduction Laws.complex

theorem listRule87_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule87.conditions listRule87.body listRule87.result listRule87.integrals := by
  refine L.reduction (derivative% listRule87) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule87, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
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
  have hn1 : I.root (f + g * x) 2 ≠ 0 := fun h => H7 (by linear_combination I.root (a + c * x ^ 2) 2 * h)
  have hn2 := L.of_root_ne H5 hn1
  have hn3 : f + g * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : I.root (a + c * x ^ 2) 2 ≠ 0 := fun h => H7 (by linear_combination I.root (f + g * x) 2 * h)
  have hn5 := L.of_root_ne H6 hn4
  have hn6 : a + c * x ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨hp1.1, ⟨H5, H6⟩, H7⟩, ⟨⟨⟨⟨⟨hp1.1, H5⟩, H6⟩, mul_ne_zero (mul_ne_zero (H3) (H1)) (H2)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H1)) (H2)⟩, fun _ => hn3, fun _ => hn6⟩, ?_⟩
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

theorem listRule87_fractional_real : listRule87.HoldsF .real := listRule87_reduction Laws.real

theorem listRule87_fractional_complex : listRule87.HoldsF .complex := listRule87_reduction Laws.complex

theorem listRule92_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" listRule92.conditions listRule92.body listRule92.result listRule92.integrals := by
  refine L.reduction_near (derivative% listRule92) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule92, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hn1 := L.of_root_ne H6 H7
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : g ^ 2 - 4 * f * 0 ≠ 0 := by
    rw [show g ^ 2 - 4 * f * 0 = g ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn3 : f + g * x ≠ 0 := fun h => E.quadratic f g 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn2 (by linear_combination 1 * h)
  have hn4 : f + g * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (H7) ((L.root_ne H5 hn4))
  refine ⟨⟨hp1.1, ⟨H5, H6⟩, hn5⟩, ⟨⟨⟨⟨⟨hp1.1, H5⟩, H6⟩, mul_ne_zero (H3) (H1)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H1)⟩, fun _ => hn4, fun _ => hn1⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne H5 hn4)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) - c * x ^ 2 + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X2 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(b * x) - c * x ^ 2 + X3 ^ 2) + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  generalize eD4 : c * d ^ 2 + -1 * b * d * e + (-(b * x) - c * x ^ 2 + X3 ^ 2) * e ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem listRule92_fractional_real : listRule92.HoldsF .real := listRule92_reduction Laws.real .real

theorem listRule92_fractional_complex : listRule92.HoldsF .complex := listRule92_reduction Laws.complex .complex

theorem listRule93_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" listRule93.conditions listRule93.body listRule93.result listRule93.integrals := by
  refine L.reduction_near (derivative% listRule93) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule93, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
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
  have hn2 : g ^ 2 - 4 * f * 0 ≠ 0 := by
    rw [show g ^ 2 - 4 * f * 0 = g ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn3 : f + g * x ≠ 0 := fun h => E.quadratic f g 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn2 (by linear_combination 1 * h)
  have hn4 : f + g * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (H7) ((L.root_ne H5 hn4))
  refine ⟨⟨hp1.1, ⟨H5, H6⟩, hn5⟩, ⟨⟨⟨⟨⟨hp1.1, H5⟩, H6⟩, mul_ne_zero (H3) (H1)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H1)⟩, fun _ => hn4, fun _ => hn1⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne H5 hn4)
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

theorem listRule93_fractional_real : listRule93.HoldsF .real := listRule93_reduction Laws.real .real

theorem listRule93_fractional_complex : listRule93.HoldsF .complex := listRule93_reduction Laws.complex .complex

theorem listRule32_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule32.conditions listRule32.body listRule32.result listRule32.integrals := by
  refine L.reduction (derivative% listRule32) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule32, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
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

theorem listRule32_fractional_real : listRule32.HoldsF .real := (listRule32_reduction Laws.real).noIntegrals

theorem listRule32_fractional_complex : listRule32.HoldsF .complex := (listRule32_reduction Laws.complex).noIntegrals

theorem listRule14_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule14.conditions listRule14.body listRule14.result listRule14.integrals := by
  refine L.reduction (derivative% listRule14) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule14, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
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

theorem listRule14_fractional_real : listRule14.HoldsF .real := (listRule14_reduction Laws.real).noIntegrals

theorem listRule14_fractional_complex : listRule14.HoldsF .complex := (listRule14_reduction Laws.complex).noIntegrals

end

end OSR.Rubi.S1_2_1_4List
