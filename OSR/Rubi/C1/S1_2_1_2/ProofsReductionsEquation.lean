module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: reductions with an equation between the parameters -/

namespace OSR.Rubi.S1_2_1_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule1_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule1.conditions listRule1.body listRule1.result listRule1.integrals := by
  refine L.reduction (derivative% listRule1) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule1, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H3, H4⟩ := hF
  have hn2 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x) * ((d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hz1 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H2 (-2) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.int_pow (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e * x) ^ k1 * (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ H4)
      (by push_cast; ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * (b * e - c * d + c * e * x) * e ^ (-2 : ℤ) by (field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul e, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hb1 : (d + e * x) ^ k1 = (d + e * x) ^ k1 := rfl
  have hp2 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜)) (r := P.pow (d + e * x) m * (d + e * x) ^ k1) 1 k1 H3 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hn3 : d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x ≠ 0 := by
    rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x = ((b * e - c * d + c * e * x)) / (e ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (hn2) (pow_ne_zero _ H2)
  have hp3 := L.int_pow (v := d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x) (e := (k1 : 𝕜)) (r := (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (hn3)
      (by push_cast; ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x = (b * e - c * d + c * e * x) * e ^ (-2 : ℤ) by (field_simp <;> ring), mul_zpow, ← zpow_mul e, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨hp2.1, ⟨H1, H2⟩, hp3.1⟩, ?_⟩
  ring

theorem listRule1_fractional_real : listRule1.HoldsF .real := listRule1_reduction Laws.real

theorem listRule1_fractional_complex : listRule1.HoldsF .complex := listRule1_reduction Laws.complex

theorem listRule26_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule26.conditions listRule26.body listRule26.result listRule26.integrals := by
  refine L.reduction (derivative% listRule26) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule26, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hp1 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * ((-d + e * x) * (d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : c * (p + 1) ≠ 0 := by
    rw [show c * (p + 1) = c * (p + 1) by ring]
    exact mul_ne_zero (hn2) (H2)
  refine ⟨hp1.1, ⟨⟨hp1.1, hn3⟩, hn3⟩, ?_⟩
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem listRule26_fractional_real : listRule26.HoldsF .real := listRule26_reduction Laws.real

theorem listRule26_fractional_complex : listRule26.HoldsF .complex := listRule26_reduction Laws.complex

theorem listRule29_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule29.conditions listRule29.body listRule29.result listRule29.integrals := by
  refine L.reduction (derivative% listRule29) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule29, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨hp1.1, H5⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule29_fractional_real : listRule29.HoldsF .real := listRule29_reduction Laws.real

theorem listRule29_fractional_complex : listRule29.HoldsF .complex := listRule29_reduction Laws.complex

theorem listRule35_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule35.conditions listRule35.body listRule35.result listRule35.integrals := by
  refine L.reduction (derivative% listRule35) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule35, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := m + 2) (r := P.pow (d + e * x) m * (d + e * x) ^ 2) 1 2 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp4.1, hp5.1⟩, ⟨⟨⟨hp1.1, H4⟩, mul_ne_zero (H2) (H1)⟩, mul_ne_zero (pow_ne_zero _ (H2)) (H1)⟩, ?_⟩
  have hx1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : m + p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem listRule35_fractional_real : listRule35.HoldsF .real := listRule35_reduction Laws.real

theorem listRule35_fractional_complex : listRule35.HoldsF .complex := listRule35_reduction Laws.complex

theorem listRule41_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule41.conditions listRule41.body listRule41.result listRule41.integrals := by
  refine L.reduction (derivative% listRule41) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule41, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H2, H3⟩ := hc
  have Hc := H2
  have H1 : e ≠ 0 := fun h => by
    have h1 : c * d ^ 2 = 0 := by linear_combination hq1 + (b * d - a * e) * h
    have h2 : d = 0 := by simpa [Hc] using h1
    exact L.pow.ne_zero _ _ hF.1 (by rw [h, h2]; ring)
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule41_fractional_real : listRule41.HoldsF .real := listRule41_reduction Laws.real

theorem listRule41_fractional_complex : listRule41.HoldsF .complex := listRule41_reduction Laws.complex

theorem listRule94_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule94.conditions listRule94.body listRule94.result listRule94.integrals := by
  refine L.reduction (derivative% listRule94) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule94, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, H2⟩ := hc
  obtain rfl : m = (-1) * 2 * (p + 1) := by linear_combination hq1
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := ((-1) * 2 * (p + 1)) + 1) (r := P.pow (d + e * x) ((-1) * 2 * (p + 1)) * (d + e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := ((-1) * 2 * (p + 1)) + 1 + -1) (r := P.pow (d + e * x) ((-1) * 2 * (p + 1))) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + c * x ^ 2) (e := p + -1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := ((-1) * 2 * (p + 1)) + 2) (r := P.pow (d + e * x) ((-1) * 2 * (p + 1)) * (d + e * x) ^ 2) 1 2 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := a + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : 2 * (((-1) * 2 * (p + 1)) + 1) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show 2 * (((-1) * 2 * (p + 1)) + 1) * (c * d ^ 2 + a * e ^ 2) = (-2) * (a * e ^ 2 + c * d ^ 2) * (2 * p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H2)
  refine ⟨⟨hp4.1, hp5.1⟩, ⟨⟨⟨hp1.1, H4⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn3 : ((-1) * 2 * (p + 1)) + 1 ≠ 0 := fun h => H2 (by linear_combination -h)
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) ((-1) * 2 * (p + 1)) = X2 at *
  generalize eD1 : a + c * x ^ 2 = D1 at *
  generalize eD2 : ((-1) * 2 * (p + 1)) + 1 = D2 at *
  generalize eD3 : c * d ^ 2 + a * e ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem listRule94_fractional_real : listRule94.HoldsF .real := listRule94_reduction Laws.real

theorem listRule94_fractional_complex : listRule94.HoldsF .complex := listRule94_reduction Laws.complex

theorem listRule101_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule101.conditions listRule101.body listRule101.result listRule101.integrals := by
  refine L.reduction (derivative% listRule101) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule101, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, H2⟩ := hc
  obtain rfl : m = (-1) * 2 * p - 3 := by linear_combination hq1
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + -1) (r := P.pow (d + e * x) ((-1) * 2 * p - 3) * (d + e * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + -1 * 1) (r := P.pow (d + e * x) ((-1) * 2 * p - 3) * (d + e * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn2 : (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * (4 * a * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H2)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H3, hp1.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  have hn3 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) ((-1) * 2 * p - 3) = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem listRule101_fractional_real : listRule101.HoldsF .real := listRule101_reduction Laws.real

theorem listRule101_fractional_complex : listRule101.HoldsF .complex := listRule101_reduction Laws.complex

theorem listRule27_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule27.conditions listRule27.body listRule27.result listRule27.integrals := by
  refine L.reduction (derivative% listRule27) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule27, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e * x) ^ k1) k1 (L.pow.ne_zero _ _ H3)
      (by push_cast; ring) (rfl)
  have hn2 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x) * ((d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hz1 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H2 (-2) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ^ k1 = (d + e * x) ^ k1 * (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹ := by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * (b * e - c * d + c * e * x) * e ^ (-2 : ℤ) by (field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul e, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1]
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := (k1 : 𝕜) + p) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * ((d + e * x) ^ k1 * (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹)) 1 k1 H4 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hn3 : d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * x * e⁻¹ ≠ 0 := by
    rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * x * e⁻¹ = ((b * e - c * d + c * e * x)) / (e ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (hn2) (pow_ne_zero _ H2)
  have hp3 := L.int_pow (v := d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * x * e⁻¹) (e := (k1 : 𝕜)) (r := (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (hn3)
      (by push_cast; ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * x * e⁻¹ = (b * e - c * d + c * e * x) * e ^ (-2 : ℤ) by (field_simp <;> ring), mul_zpow, ← zpow_mul e, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hn4 : (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹ ≠ 0 := by
    rw [show (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹ = ((b * e - c * d + c * e * x) ^ k1) / ((e ^ k1) ^ 2) by (generalize e ^ k1 = X4 at *; generalize (b * e - c * d + c * e * x) ^ k1 = X3 at *; field_simp <;> ring)]
    exact div_ne_zero ((zpow_ne_zero k1 hn2)) (pow_ne_zero _ (zpow_ne_zero k1 H2))
  refine ⟨⟨hp2.1, ⟨⟨H1, H2⟩, hp3.1⟩, hn4⟩, ?_⟩
  have hx2 : (b * e - c * d + c * e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X1 at *
  generalize (d + e * x) ^ k1 = X2 at *
  generalize (b * e - c * d + c * e * x) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  field_simp

theorem listRule27_fractional_real : listRule27.HoldsF .real := listRule27_reduction Laws.real

theorem listRule27_fractional_complex : listRule27.HoldsF .complex := listRule27_reduction Laws.complex

theorem listRule30_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule30.conditions listRule30.body listRule30.result listRule30.integrals := by
  refine L.reduction (derivative% listRule30) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule30, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * ((-d + e * x) * (d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : c * (m + 2 * p + 1) ≠ 0 := by
    rw [show c * (m + 2 * p + 1) = c * (m + 2 * p + 1) by ring]
    exact mul_ne_zero (hn2) (H2)
  refine ⟨⟨hp1.1, H4⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule30_fractional_real : listRule30.HoldsF .real := listRule30_reduction Laws.real

theorem listRule30_fractional_complex : listRule30.HoldsF .complex := listRule30_reduction Laws.complex

theorem listRule37_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule37.conditions listRule37.body listRule37.result listRule37.integrals := by
  refine L.reduction (derivative% listRule37) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule37, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H4⟩, mul_ne_zero (H2) (H1)⟩, mul_ne_zero (pow_ne_zero _ (H2)) (H1)⟩, ?_⟩
  have hx1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem listRule37_fractional_real : listRule37.HoldsF .real := listRule37_reduction Laws.real

theorem listRule37_fractional_complex : listRule37.HoldsF .complex := listRule37_reduction Laws.complex

theorem listRule43_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule43.conditions listRule43.body listRule43.result listRule43.integrals := by
  refine L.reduction (derivative% listRule43) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule43, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H3⟩ := hc
  have Hc := H3
  have H2 : e ≠ 0 := fun h => by
    have h1 : c * d ^ 2 = 0 := by linear_combination hq1 + (b * d - a * e) * h
    have h2 : d = 0 := by simpa [Hc] using h1
    exact L.pow.ne_zero _ _ hF.1 (by rw [h, h2]; ring)
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨hp1.1, H5⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H3) (H1)⟩, mul_ne_zero (H3) (H1)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule43_fractional_real : listRule43.HoldsF .real := listRule43_reduction Laws.real

theorem listRule43_fractional_complex : listRule43.HoldsF .complex := listRule43_reduction Laws.complex

theorem listRule59_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule59.conditions listRule59.body listRule59.result listRule59.integrals := by
  refine L.reduction (derivative% listRule59) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule59, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H2, H3⟩ := hc
  obtain rfl : e = 2 * c * d / b := (eq_div_iff H2).2 (by linear_combination -hq1)
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := d + 2 * c * d / b * x) (e := m + -1 * 1) (r := P.pow (d + 2 * c * d / b * x) m * (d + 2 * c * d / b * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 (1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + 2 * c * d / b * x) (e := m + -1 * 1 + -1) (r := P.pow (d + 2 * c * d / b * x) m * ((d + 2 * c * d / b * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) 1 (0) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d + 2 * c * d / b * x) (e := m + -1 * 2) (r := P.pow (d + 2 * c * d / b * x) m * ((d + 2 * c * d / b * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero H2 H3⟩, mul_ne_zero H2 H3⟩, ?_⟩
  have hx1 := L.pow.ne_zero _ _ H4
  have hs : d + 2 * c * d / b * x = d * (b + 2 * c * x) / b := by field_simp
  generalize P.pow (d + 2 * c * d / b * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  rw [hs] at hx1 ⊢
  have hd : d ≠ 0 := fun h => hx1 (by rw [h]; ring)
  have hn1 : b + 2 * c * x ≠ 0 := fun h => hx1 (by rw [h]; ring)
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD2
  ring

theorem listRule59_fractional_real : listRule59.HoldsF .real := listRule59_reduction Laws.real

theorem listRule59_fractional_complex : listRule59.HoldsF .complex := listRule59_reduction Laws.complex

theorem listRule95_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule95.conditions listRule95.body listRule95.result listRule95.integrals := by
  refine L.reduction (derivative% listRule95) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule95, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, H2⟩ := hc
  obtain rfl : m = (-1) * 2 * (p + 1) := by linear_combination hq1
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := ((-1) * 2 * (p + 1)) + -1 * 1) (r := P.pow (d + e * x) ((-1) * 2 * (p + 1)) * (d + e * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := ((-1) * 2 * (p + 1)) + -1 * 1 + -1) (r := P.pow (d + e * x) ((-1) * 2 * (p + 1)) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d + e * x) (e := ((-1) * 2 * (p + 1)) + -1 * 2) (r := P.pow (d + e * x) ((-1) * 2 * (p + 1)) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn2 : (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * (4 * a * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H2)
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  have hn3 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) ((-1) * 2 * (p + 1)) = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem listRule95_fractional_real : listRule95.HoldsF .real := listRule95_reduction Laws.real

theorem listRule95_fractional_complex : listRule95.HoldsF .complex := listRule95_reduction Laws.complex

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
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  obtain rfl : m = (-1) * 2 * p - 3 := by linear_combination hq1
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + -1) (r := P.pow (d + e * x) ((-1) * 2 * p - 3) * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + -1 * 1) (r := P.pow (d + e * x) ((-1) * 2 * p - 3) * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H4, hp1.1⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)) (H3)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)) (H3)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) ((-1) * 2 * p - 3) = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule102_fractional_real : listRule102.HoldsF .real := listRule102_reduction Laws.real

theorem listRule102_fractional_complex : listRule102.HoldsF .complex := listRule102_reduction Laws.complex

theorem listRule5_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule5.conditions listRule5.body listRule5.result listRule5.integrals := by
  refine L.reduction (derivative% listRule5) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule5, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, hq1, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hn2 : d + e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * ((b * e - c * d + c * e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x) * ((d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hz1 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H2 (-2) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.int_pow (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e * x) ^ k1 * (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ hF)
      (by push_cast; ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * (b * e - c * d + c * e * x) * e ^ (-2 : ℤ) by (field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul e, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hn4 : d + e * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hz2 : (d + e * x) ^ (k1 + 1) = (d + e * x) ^ k1 * (d + e * x) := zpow_shift (n := k1) hn2 1 1 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜) + 1) (r := (d + e * x) ^ k1 * (d + e * x)) (k1 + 1) (hn4)
      (by push_cast; ring) (hz2)
  have hn5 : d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x ≠ 0 := by
    rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x = ((b * e - c * d + c * e * x)) / (e ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (hn3) (pow_ne_zero _ H2)
  have hp3 := L.int_pow (v := d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x) (e := (k1 : 𝕜)) (r := (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (hn5)
      (by push_cast; ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x = (b * e - c * d + c * e * x) * e ^ (-2 : ℤ) by (field_simp <;> ring), mul_zpow, ← zpow_mul e, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨hp2.1, ⟨H1, H2⟩, hp3.1⟩, ?_⟩
  ring

theorem listRule5_fractional_real : listRule5.HoldsF .real := listRule5_reduction Laws.real

theorem listRule5_fractional_complex : listRule5.HoldsF .complex := listRule5_reduction Laws.complex

theorem listRule25_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule25.conditions listRule25.body listRule25.result listRule25.integrals := by
  refine L.reduction (derivative% listRule25) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule25, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨hp1.1, ⟨⟨hp1.1, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩, ?_⟩
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem listRule25_fractional_real : listRule25.HoldsF .real := listRule25_reduction Laws.real

theorem listRule25_fractional_complex : listRule25.HoldsF .complex := listRule25_reduction Laws.complex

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
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : c ≠ 0 := fun h => H2 (by
    rw [show -(c * d ^ 2) / e ^ 2 = c * (-d ^ 2 / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : d ≠ 0 := fun h => H2 (by
    rw [show -(c * d ^ 2) / e ^ 2 = d * (-(c * d) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn4 : 2 * c * d * (m + p + 1) ≠ 0 := by
    rw [show 2 * c * d * (m + p + 1) = 2 * c * d * (m + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)) (H3)
  have hn5 : 2 * d * (m + p + 1) ≠ 0 := by
    rw [show 2 * d * (m + p + 1) = 2 * d * (m + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn3)) (H3)
  refine ⟨⟨hp4.1, H5⟩, ⟨⟨⟨H4, hp1.1⟩, hn4⟩, hn5⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule32_fractional_real : listRule32.HoldsF .real := listRule32_reduction Laws.real

theorem listRule32_fractional_complex : listRule32.HoldsF .complex := listRule32_reduction Laws.complex

theorem listRule39_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule39.conditions listRule39.body listRule39.result listRule39.integrals := by
  refine L.reduction (derivative% listRule39) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule39, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, H2, H3⟩ := hc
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
  have hp4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H1 (by
    rw [show b ^ 2 + -4 * (d * (b * e - c * d) / e ^ 2) * c = (b * e - 2 * c * d) * ((b * e - 2 * c * d) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : e * (p + 1) * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c) ≠ 0 := by
    rw [show e * (p + 1) * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c) = ((b * e - 2 * c * d) ^ 2 * (p + 1)) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hn2) (H3)) (H2)
  have hn4 : (p + 1) * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c) ≠ 0 := by
    rw [show (p + 1) * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c) = ((b * e - 2 * c * d) ^ 2 * (p + 1)) / (e ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hn2) (H3)) (pow_ne_zero _ H2)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H4, hp1.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn5 : b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c ≠ 0 := by
    rw [show b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c = ((b * e - 2 * c * d) ^ 2) / (e ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (pow_ne_zero _ hn2) (pow_ne_zero _ H2)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem listRule39_fractional_real : listRule39.HoldsF .real := listRule39_reduction Laws.real

theorem listRule39_fractional_complex : listRule39.HoldsF .complex := listRule39_reduction Laws.complex

theorem listRule44_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule44.conditions listRule44.body listRule44.result listRule44.integrals := by
  refine L.reduction (derivative% listRule44) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule44, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, Hc⟩ := hc
  have H2 : e ≠ 0 := fun h => by
    have h1 : c * d ^ 2 = 0 := by linear_combination hq1 + (-(a * e)) * h
    have h2 : d = 0 := by simpa [Hc] using h1
    exact L.pow.ne_zero _ _ hF.1 (by rw [h, h2]; ring)
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * ((-d + e * x) * (d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : c * (m + 2 * p + 1) ≠ 0 := by
    rw [show c * (m + 2 * p + 1) = c * (m + 2 * p + 1) by ring]
    exact mul_ne_zero (hn2) (H1)
  refine ⟨⟨hp1.1, H4⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule44_fractional_real : listRule44.HoldsF .real := listRule44_reduction Laws.real

theorem listRule44_fractional_complex : listRule44.HoldsF .complex := listRule44_reduction Laws.complex

theorem listRule93_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule93.conditions listRule93.body listRule93.result listRule93.integrals := by
  refine L.reduction (derivative% listRule93) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule93, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, H2⟩ := hc
  obtain rfl : m = (-1) * 2 * (p + 1) := by linear_combination hq1
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := ((-1) * 2 * (p + 1)) + 1) (r := P.pow (d + e * x) ((-1) * 2 * (p + 1)) * (d + e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := ((-1) * 2 * (p + 1)) + 1 + -1) (r := P.pow (d + e * x) ((-1) * 2 * (p + 1))) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := ((-1) * 2 * (p + 1)) + 2) (r := P.pow (d + e * x) ((-1) * 2 * (p + 1)) * (d + e * x) ^ 2) 1 2 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : 2 * (((-1) * 2 * (p + 1)) + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show 2 * (((-1) * 2 * (p + 1)) + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = (-2) * (a * e ^ 2 - b * d * e + c * d ^ 2) * (2 * p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H2)
  refine ⟨⟨hp4.1, hp5.1⟩, ⟨⟨⟨hp1.1, H4⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn3 : ((-1) * 2 * (p + 1)) + 1 ≠ 0 := fun h => H2 (by linear_combination -h)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) ((-1) * 2 * (p + 1)) = X2 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : ((-1) * 2 * (p + 1)) + 1 = D2 at *
  generalize eD3 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem listRule93_fractional_real : listRule93.HoldsF .real := listRule93_reduction Laws.real

theorem listRule93_fractional_complex : listRule93.HoldsF .complex := listRule93_reduction Laws.complex

theorem listRule96_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule96.conditions listRule96.body listRule96.result listRule96.integrals := by
  refine L.reduction (derivative% listRule96) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule96, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  obtain rfl : m = (-1) * 2 * (p + 1) := by linear_combination hq1
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := ((-1) * 2 * (p + 1)) + -1 * 1) (r := P.pow (d + e * x) ((-1) * 2 * (p + 1)) * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := ((-1) * 2 * (p + 1)) + -1 * 1 + -1) (r := P.pow (d + e * x) ((-1) * 2 * (p + 1)) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d + e * x) (e := ((-1) * 2 * (p + 1)) + -1 * 2) (r := P.pow (d + e * x) ((-1) * 2 * (p + 1)) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : p + 1 ≠ 0 := fun h => H1 (by linear_combination -2 * h)
  have hn2 : 2 * a * c * (p + 1) ≠ 0 := by
    rw [show 2 * a * c * (p + 1) = 2 * a * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)) (hn1)
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) ((-1) * 2 * (p + 1)) = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule96_fractional_real : listRule96.HoldsF .real := listRule96_reduction Laws.real

theorem listRule96_fractional_complex : listRule96.HoldsF .complex := listRule96_reduction Laws.complex

theorem listRule66_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule66.conditions listRule66.body listRule66.result listRule66.integrals := by
  refine L.reduction (derivative% listRule66) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule66, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, H2, H3, H4⟩ := hc
  have hn1 : -e ≠ 0 := fun h => H2 (by linear_combination -h)
  obtain rfl : b = (-1) * 2 * c * d / -e := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + (-1) * 2 * c * d / -e * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + (-1) * 2 * c * d / -e * x + c * x ^ 2) p * (a + (-1) * 2 * c * d / -e * x + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + (-1) * 2 * c * d / -e * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + (-1) * 2 * c * d / -e * x + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d + e * x) (e := m + 2) (r := P.pow (d + e * x) m * (d + e * x) ^ 2) 1 2 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn2 : c ≠ 0 := fun h => H3 (by
    rw [show (-1) * 2 * c * d / -e = c * (2 * d / e) by (field_simp <;> ring), h, zero_mul])
  have hn3 : d ≠ 0 := fun h => H3 (by
    rw [show (-1) * 2 * c * d / -e = d * (2 * c / e) by (field_simp <;> ring), h, zero_mul])
  have hn4 : a * e ^ 2 - c * d ^ 2 ≠ 0 := fun h => H1 (by
    rw [show ((-1) * 2 * c * d / -e) ^ 2 + -4 * a * c = (a * e ^ 2 - c * d ^ 2) * ((-1) * 4 * c / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn5 : d ^ 2 * (m + 1) * (((-1) * 2 * c * d / -e) ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show d ^ 2 * (m + 1) * (((-1) * 2 * c * d / -e) ^ 2 + -1 * 4 * a * c) = ((-4) * (m + 1) * c * d ^ 2 * (a * e ^ 2 - c * d ^ 2)) / (e ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn2)) (pow_ne_zero _ hn3)) (hn4)) (pow_ne_zero _ H2)
  refine ⟨⟨hp5.1, H6⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn5⟩, hn5⟩, ?_⟩
  have hn6 : ((-1) * 2 * c * d / -e) ^ 2 + -1 * 4 * a * c ≠ 0 := by
    rw [show ((-1) * 2 * c * d / -e) ^ 2 + -1 * 4 * a * c = ((-4) * c * (a * e ^ 2 - c * d ^ 2)) / (e ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn4)) (pow_ne_zero _ H2)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + (-1) * 2 * c * d / -e * x + c * x ^ 2) p = X2 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : ((-1) * 2 * c * d / -e) ^ 2 + -1 * 4 * a * c = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem listRule66_fractional_real : listRule66.HoldsF .real := listRule66_reduction Laws.real

theorem listRule66_fractional_complex : listRule66.HoldsF .complex := listRule66_reduction Laws.complex

theorem listRule45_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule45.conditions listRule45.body listRule45.result listRule45.integrals := by
  refine L.reduction (derivative% listRule45) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule45, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H1 (by
    rw [show b ^ 2 + -4 * (d * (b * e - c * d) / e ^ 2) * c = (b * e - 2 * c * d) * ((b * e - 2 * c * d) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : (m + p + 1) * (2 * c * d + -1 * b * e) ≠ 0 := by
    rw [show (m + p + 1) * (2 * c * d + -1 * b * e) = (-1) * (b * e - 2 * c * d) * (m + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H2)
  refine ⟨⟨hp4.1, H5⟩, ⟨⟨⟨H4, hp1.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn4 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + p + 1 = D2 at *
  generalize eD3 : 2 * c * d + -1 * b * e = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem listRule45_fractional_real : listRule45.HoldsF .real := listRule45_reduction Laws.real

theorem listRule45_fractional_complex : listRule45.HoldsF .complex := listRule45_reduction Laws.complex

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
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, H2⟩ := hc
  obtain rfl : m = (-1) * 2 * p - 3 := by linear_combination hq1
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + 1) (r := P.pow (d + e * x) ((-1) * 2 * p - 3) * (d + e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + 1 + -1) (r := P.pow (d + e * x) ((-1) * 2 * p - 3)) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : (((-1) * 2 * p - 3) + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show (((-1) * 2 * p - 3) + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = (-2) * (a * e ^ 2 - b * d * e + c * d ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H2)
  refine ⟨⟨hp1.1, H4⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, mul_ne_zero (by norm_num) (H1)⟩, ?_⟩
  have hn3 : ((-1) * 2 * p - 3) + 1 ≠ 0 := by
    rw [show ((-1) * 2 * p - 3) + 1 = (-2) * (p + 1) by ring]
    exact mul_ne_zero (by norm_num) (H2)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) ((-1) * 2 * p - 3) = X2 at *
  generalize eD1 : ((-1) * 2 * p - 3) + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule103_fractional_real : listRule103.HoldsF .real := listRule103_reduction Laws.real

theorem listRule103_fractional_complex : listRule103.HoldsF .complex := listRule103_reduction Laws.complex

theorem listRule31_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule31.conditions listRule31.body listRule31.result listRule31.integrals := by
  refine L.reduction (derivative% listRule31) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule31, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, H2, H3⟩ := hc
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
  have hp4 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H1 (by
    rw [show b ^ 2 + -4 * (d * (b * e - c * d) / e ^ 2) * c = (b * e - 2 * c * d) * ((b * e - 2 * c * d) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : (m + p + 1) * (2 * c * d + -1 * b * e) ≠ 0 := by
    rw [show (m + p + 1) * (2 * c * d + -1 * b * e) = (-1) * (b * e - 2 * c * d) * (m + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H3)
  refine ⟨⟨hp4.1, H5⟩, ⟨⟨⟨H4, hp1.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn4 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + p + 1 = D2 at *
  generalize eD3 : 2 * c * d + -1 * b * e = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem listRule31_fractional_real : listRule31.HoldsF .real := listRule31_reduction Laws.real

theorem listRule31_fractional_complex : listRule31.HoldsF .complex := listRule31_reduction Laws.complex

theorem listRule54_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule54.conditions listRule54.body listRule54.result listRule54.integrals := by
  refine L.reduction (derivative% listRule54) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule54, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, hq1, H2⟩ := hc
  have hb : b ≠ 0 := fun h => H1 (by
    have h1 : c * d = 0 := by linear_combination hq1 / 2 + e / 2 * h
    have h2 : c = 0 := by simpa [H2] using h1
    rw [h, h2]; ring)
  obtain rfl : e = 2 * c * d / b := (eq_div_iff hb).2 (by linear_combination -hq1)
  have hs : d + 2 * c * d / b * x = d * (b + 2 * c * x) / b := by field_simp
  have hn1 : b + 2 * c * x ≠ 0 := fun h => hF (by rw [hs, h]; ring)
  have hn2 : a + b * x + c * x ^ 2 ≠ 0 := fun h => hF (by rw [h, mul_zero])
  have hn3 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => H1 (by linear_combination h)
  refine ⟨⟨hn1, hn2⟩, ⟨mul_ne_zero H2 hn3, mul_ne_zero (pow_ne_zero _ H2) hn3⟩, ?_⟩
  rw [hs]
  generalize hD : b ^ 2 + -1 * 4 * a * c = D at *
  generalize hQ : a + b * x + c * x ^ 2 = Q at *
  field_simp
  subst hD hQ
  ring

theorem listRule54_fractional_real : listRule54.HoldsF .real := listRule54_reduction Laws.real

theorem listRule54_fractional_complex : listRule54.HoldsF .complex := listRule54_reduction Laws.complex

theorem listRule104_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule104.conditions listRule104.body listRule104.result listRule104.integrals := by
  refine L.reduction (derivative% listRule104) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule104, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, H2⟩ := hc
  obtain rfl : m = (-1) * 2 * p - 3 := by linear_combination hq1
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + 1) (r := P.pow (d + e * x) ((-1) * 2 * p - 3) * (d + e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + 1 + -1) (r := P.pow (d + e * x) ((-1) * 2 * p - 3)) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c * x ^ 2) p) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : (((-1) * 2 * p - 3) + 1) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show (((-1) * 2 * p - 3) + 1) * (c * d ^ 2 + a * e ^ 2) = (-2) * (a * e ^ 2 + c * d ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H2)
  refine ⟨⟨hp1.1, H4⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, H1⟩, ?_⟩
  have hn3 : ((-1) * 2 * p - 3) + 1 ≠ 0 := by
    rw [show ((-1) * 2 * p - 3) + 1 = (-2) * (p + 1) by ring]
    exact mul_ne_zero (by norm_num) (H2)
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) ((-1) * 2 * p - 3) = X2 at *
  generalize eD1 : ((-1) * 2 * p - 3) + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + a * e ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule104_fractional_real : listRule104.HoldsF .real := listRule104_reduction Laws.real

theorem listRule104_fractional_complex : listRule104.HoldsF .complex := listRule104_reduction Laws.complex

end

end OSR.Rubi.S1_2_1_2
