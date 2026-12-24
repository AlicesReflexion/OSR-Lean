module

public import OSR.Rubi.C1.S1_1_2_2.Stated5
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.2: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_1_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_complexCoefficients_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule11_complexCoefficients.conditions rule11_complexCoefficients.body rule11_complexCoefficients.result rule11_complexCoefficients.integrals := by
  refine L.reduction (derivative% rule11_complexCoefficients) rfl (by decide) fun env hc x hF => ?_
  simp only [rule11_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H5, H6, H7⟩ := hF
  replace H6 := H6.resolve_left (Laws.not_int 5 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := c * x) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow (c
      * x) ((k1 : 𝕜) / 2) * (c * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := 1 * 4⁻¹) (r := P.pow (a + b * x ^ 2) (5 * 4⁻¹)
      * (a + b * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c * x) (e := (k1 : 𝕜) / 2 + -1 * 1 + -1) (r := P.pow (c
      * x) ((k1 : 𝕜) / 2) * ((c * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := 1 * 4⁻¹ + -1) (r := P.pow (a + b * x ^ 2) (5
      * 4⁻¹) * ((a + b * x ^ 2) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := c * x) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow (c
      * x) ((k1 : 𝕜) / 2) * ((c * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : (k1 : 𝕜) - 3 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn2 : b * (2 * ((k1 : 𝕜) / 2) + -1 * 3) * (P.pow (a + b * x ^ 2) (5 * 4⁻¹) * (a + b
      * x ^ 2)⁻¹) ≠ 0 := by
    rw [show b * (2 * ((k1 : 𝕜) / 2) + -1 * 3) * (P.pow (a + b * x ^ 2) (5 * 4⁻¹) * (a + b
        * x ^ 2)⁻¹) = (((k1 : 𝕜) - 3) * P.pow (a + b * x ^ 2) (5 * 4⁻¹) * b) / ((a + b
        * x ^ 2)) by (generalize P.pow (a + b * x ^ 2) (5 * 4⁻¹) = X2 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H7)) (H4)) ((L.pow.ne_zero _ _ H6))
  have hn3 : b * (2 * ((k1 : 𝕜) / 2) + -1 * 3) ≠ 0 := by
    rw [show b * (2 * ((k1 : 𝕜) / 2) + -1 * 3) = ((k1 : 𝕜) - 3) * b by (field_simp; ring)]
    exact mul_ne_zero (hn1) (H4)
  refine ⟨⟨hp5.1, Or.inr H6, H7⟩, ⟨⟨hp1.1, Or.inr hp2.1, hn2⟩, hn3⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination c * h)
  have hn5 : 2 * ((k1 : 𝕜) / 2) + -1 * 3 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx2 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (c * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (a + b * x ^ 2) (5 * 4⁻¹) = X2 at *
  generalize eD1 : 2 * ((k1 : 𝕜) / 2) + -1 * 3 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule11_complexCoefficients_fractional_real : rule11_complexCoefficients.HoldsF .real := rule11_complexCoefficients_reduction Laws.real .real

theorem rule11_complexCoefficients_fractional_complex : rule11_complexCoefficients.HoldsF .complex := rule11_complexCoefficients_reduction Laws.complex .complex

theorem rule12_complexCoefficients_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule12_complexCoefficients.conditions rule12_complexCoefficients.body rule12_complexCoefficients.result rule12_complexCoefficients.integrals := by
  refine L.reduction (derivative% rule12_complexCoefficients) rfl (by decide) fun env hc x hF => ?_
  simp only [rule12_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, H2, H3⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H4, H5, H6⟩ := hF
  replace H5 := H5.resolve_left (Laws.not_int 5 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := c * x) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (c * x) ((k1 : 𝕜) / 2)
      * (c * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := 1 * 4⁻¹) (r := P.pow (a + b * x ^ 2) (5 * 4⁻¹)
      * (a + b * x ^ 2)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c * x) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (c
      * x) ((k1 : 𝕜) / 2)) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := 1 * 4⁻¹ + -1) (r := P.pow (a + b * x ^ 2) (5
      * 4⁻¹) * ((a + b * x ^ 2) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := c * x) (e := (k1 : 𝕜) / 2 + 2) (r := P.pow (c * x) ((k1 : 𝕜) / 2)
      * (c * x) ^ 2) 1 2 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn2 : a * c * ((k1 : 𝕜) / 2 + 1) * (P.pow (a + b * x ^ 2) (5 * 4⁻¹) * (a + b
      * x ^ 2)⁻¹) ≠ 0 := by
    rw [show a * c * ((k1 : 𝕜) / 2 + 1) * (P.pow (a + b * x ^ 2) (5 * 4⁻¹) * (a + b
        * x ^ 2)⁻¹) = (P.pow (a + b * x ^ 2) (5 * 4⁻¹) * a * c * ((k1 : 𝕜) + 2)) / (2 * (a + b
        * x ^ 2)) by (generalize P.pow (a + b * x ^ 2) (5 * 4⁻¹) = X2 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H6) (H2)) (H1)) (hn1)) (mul_ne_zero
        (by norm_num) ((L.pow.ne_zero _ _ H5)))
  have hn3 : 2 * a * c ^ 2 * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show 2 * a * c ^ 2 * ((k1 : 𝕜) / 2 + 1) = a * ((k1 : 𝕜) + 2) * c ^ 2 by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (H2) (hn1)) (pow_ne_zero _ H1)
  refine ⟨⟨hp5.1, Or.inr H5, H6⟩, ⟨⟨hp1.1, Or.inr hp2.1, hn2⟩, hn3⟩, ?_⟩
  have hn4 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn1)
  have hx2 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (c * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (a + b * x ^ 2) (5 * 4⁻¹) = X2 at *
  generalize eD1 : (k1 : 𝕜) / 2 + 1 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule12_complexCoefficients_fractional_real : rule12_complexCoefficients.HoldsF .real := rule12_complexCoefficients_reduction Laws.real .real

theorem rule12_complexCoefficients_fractional_complex : rule12_complexCoefficients.HoldsF .complex := rule12_complexCoefficients_reduction Laws.complex .complex

theorem rule16_complexCoefficients_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule16_complexCoefficients.conditions rule16_complexCoefficients.body rule16_complexCoefficients.result rule16_complexCoefficients.integrals := by
  refine L.reduction_near (derivative% rule16_complexCoefficients) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule16_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, Smooth] at hc hF hN ⊢
  generalize env "c" = c, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  replace H5 := H5.resolve_left (Laws.not_int 1 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := a + b * x ^ 2) (e := 1 * 4⁻¹ + -1) (r := P.pow (a + b * x ^ 2) (1
      * 4⁻¹) * (a + b * x ^ 2)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one, one_mul])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := 5 * 4⁻¹) (r := P.pow (a + b * x ^ 2) (1 * 4⁻¹)
      * (a + b * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one, one_mul])
  simp only [hp1.2, hp2.2]
  have hn1 : c ^ 2 - 4 * 0 * 0 ≠ 0 := by
    rw [show c ^ 2 - 4 * 0 * 0 = c ^ 2 by ring]
    exact pow_ne_zero _ H1
  have hn2 : x ≠ 0 := fun h => E.quadratic 0 c 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) hn1
          (by linear_combination c * h)
  have hn3 : c * x ≠ 0 := by
    rw [show c * x = c * x by ring]
    exact mul_ne_zero (H1) (hn2)
  refine ⟨⟨H4, Or.inr hp2.1, mul_ne_zero (H6) ((L.pow.ne_zero _ _ H5))⟩, ⟨⟨H4, Or.inr H5, H6⟩,
      fun _ => hn3⟩, ?_⟩
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (a + b * x ^ 2) (1 * 4⁻¹) = X1 at *
  generalize I.root (c * x) 2 = X2 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule16_complexCoefficients_fractional_real : rule16_complexCoefficients.HoldsF .real := rule16_complexCoefficients_reduction Laws.real .real

theorem rule16_complexCoefficients_fractional_complex : rule16_complexCoefficients.HoldsF .complex := rule16_complexCoefficients_reduction Laws.complex .complex

theorem rule17_complexCoefficients_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule17_complexCoefficients.conditions rule17_complexCoefficients.body rule17_complexCoefficients.result rule17_complexCoefficients.integrals := by
  refine L.reduction_near (derivative% rule17_complexCoefficients) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule17_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, Smooth] at hc hF hN ⊢
  generalize env "c" = c, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  replace H5 := H5.resolve_left (Laws.not_int 1 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := a + b * x ^ 2) (e := 3 * 4⁻¹) (r := (P.pow (a + b * x ^ 2) (1
      * 4⁻¹))⁻¹ * (a + b * x ^ 2)) (-1) 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one, one_mul])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := 3 * 4⁻¹ + -1) (r := (P.pow (a + b * x ^ 2) (1
      * 4⁻¹))⁻¹) (-1) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one,
          one_mul])
  have hn1 : c ^ 2 - 4 * 0 * 0 ≠ 0 := by
    rw [show c ^ 2 - 4 * 0 * 0 = c ^ 2 by ring]
    exact pow_ne_zero _ H1
  have hn2 : x ≠ 0 := fun h => E.quadratic 0 c 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) hn1
          (by linear_combination c * h)
  have hn3 : c * x ≠ 0 := by
    rw [show c * x = c * x by ring]
    exact mul_ne_zero (H1) (hn2)
  have hp3 := L.half_pow (v := c * x) (e := 3 * 2⁻¹) (r := I.root (c * x) 2 * (c
      * x)) 1 (L.root_pow _ _ H4 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn4 : I.root (c * x) 2 * (c * x) * P.pow (a + b * x ^ 2) (1 * 4⁻¹) ≠ 0 := by
    rw [show I.root (c * x) 2 * (c * x) * P.pow (a + b * x ^ 2) (1 * 4⁻¹) = P.pow (a + b
        * x ^ 2) (1 * 4⁻¹) * c * x * I.root (c * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H6) (H1)) (hn2)) ((L.root_ne H4 hn3))
  have hn5 : b * I.root (c * x) 2 ≠ 0 := by
    rw [show b * I.root (c * x) 2 = b * I.root (c * x) 2 by ring]
    exact mul_ne_zero (H3) ((L.root_ne H4 hn3))
  refine ⟨⟨⟨Or.inr hp3.1, Or.inr H5⟩, hn4⟩, ⟨⟨⟨Or.inr hp1.1, H4, hn5⟩,
      mul_ne_zero (by norm_num) (H3)⟩, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (c * x) 2 ≠ 0 := (L.root_ne H4 hn3)
  have hs1 := L.root_sq _ H4
  generalize P.pow (a + b * x ^ 2) (1 * 4⁻¹) = X1 at *
  generalize I.root (c * x) 2 = X2 at *
  have hd_hs1 : x ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : c = X2 ^ 2 / x := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  field_simp
  field_simp
  ring

theorem rule17_complexCoefficients_fractional_real : rule17_complexCoefficients.HoldsF .real := rule17_complexCoefficients_reduction Laws.real .real

theorem rule17_complexCoefficients_fractional_complex : rule17_complexCoefficients.HoldsF .complex := rule17_complexCoefficients_reduction Laws.complex .complex

end OSR.Rubi.S1_1_2_2
