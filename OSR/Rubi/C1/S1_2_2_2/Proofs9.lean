module

public import OSR.Rubi.C1.S1_2_2_2.Stated5
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.2: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_2_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule32_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule32_complexCoefficients.conditions rule32_complexCoefficients.body rule32_complexCoefficients.result rule32_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule32_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨-, H2, H3, H4, H5, Hr, Hz⟩ := hc
  have H1 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d * x) (e := m + -1 * 2) (r := P.pow (d * x) m * ((d
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : 4 * c * (a + b * x ^ 2 + c * x ^ 4) ≠ 0 := by
    rw [show 4 * c * (a + b * x ^ 2 + c * x ^ 4) = 4 * c * (a + b * x ^ 2 + c * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H7)
  have hn2 : b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn3 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2) * (b + 2 * c
        * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hn4 : b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn5 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2)
        * (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  refine ⟨⟨⟨hp1.1, Hr, hn3⟩, hp1.1, Hr, hn5⟩,
      ⟨⟨Hr, (L.root_ne Hr H1)⟩,
      Hr, (L.root_ne Hr H1)⟩, ?_⟩
  have hn8 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination d * h)
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne Hr H1)
  have hs1 := L.root_sq _ Hr
  generalize P.pow (d * x) m = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X2 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + X2 * 2⁻¹ + c * x ^ 2 = D1 at *
  generalize eD2 : b * 2⁻¹ + -1 * X2 * 2⁻¹ + c * x ^ 2 = D2 at *
  generalize eD3 : (-b ^ 2 + X2 ^ 2) / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule32_complexCoefficients_fractional_real : rule32_complexCoefficients.HoldsF .real := rule32_complexCoefficients_linear Laws.real

theorem rule32_complexCoefficients_fractional_complex : rule32_complexCoefficients.HoldsF .complex := rule32_complexCoefficients_linear Laws.complex

theorem rule33_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule33_complexCoefficients.conditions rule33_complexCoefficients.body rule33_complexCoefficients.result rule33_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule33_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H2, H3, H4, H5, H6, Hr, Hz⟩ := hc
  have H1 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H7, H8⟩ := hF
  have hn1 : 4 * c * (a + b * x ^ 2 + c * x ^ 4) ≠ 0 := by
    rw [show 4 * c * (a + b * x ^ 2 + c * x ^ 4) = 4 * c * (a + b * x ^ 2 + c * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H8)
  have hn2 : b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn3 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2)
        * (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hn4 : b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn5 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2) * (b + 2 * c
        * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  refine ⟨⟨⟨H7, Hr, hn3⟩, H7, Hr, hn5⟩,
      ⟨⟨Hr, (L.root_ne Hr H1)⟩,
      Hr, (L.root_ne Hr H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne Hr H1)
  have hs1 := L.root_sq _ Hr
  generalize P.pow (d * x) m = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X2 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X2 * 2⁻¹ + c * x ^ 2 = D1 at *
  generalize eD2 : b * 2⁻¹ + X2 * 2⁻¹ + c * x ^ 2 = D2 at *
  generalize eD3 : (-b ^ 2 + X2 ^ 2) / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule33_complexCoefficients_fractional_real : rule33_complexCoefficients.HoldsF .real := rule33_complexCoefficients_linear Laws.real

theorem rule33_complexCoefficients_fractional_complex : rule33_complexCoefficients.HoldsF .complex := rule33_complexCoefficients_linear Laws.complex

theorem listRule27_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule27_complexCoefficients.conditions listRule27_complexCoefficients.body listRule27_complexCoefficients.result listRule27_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule27_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H2, H3, H4, H5, H6, Hr, Hz⟩ := hc
  have H1 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H7, H8⟩ := hF
  have hn1 : 4 * c * (a + b * x ^ 2 + c * x ^ 4) ≠ 0 := by
    rw [show 4 * c * (a + b * x ^ 2 + c * x ^ 4) = 4 * c * (a + b * x ^ 2 + c * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H8)
  have hn2 : b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn3 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2)
        * (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hn4 : b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn5 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2) * (b + 2 * c
        * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  refine ⟨⟨⟨H7, Hr, hn3⟩, H7, Hr, hn5⟩,
      ⟨⟨Hr, (L.root_ne Hr H1)⟩,
      Hr, (L.root_ne Hr H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne Hr H1)
  have hs1 := L.root_sq _ Hr
  generalize P.pow (d * x) m = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X2 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X2 * 2⁻¹ + c * x ^ 2 = D1 at *
  generalize eD2 : b * 2⁻¹ + X2 * 2⁻¹ + c * x ^ 2 = D2 at *
  generalize eD3 : (-b ^ 2 + X2 ^ 2) / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem listRule27_complexCoefficients_fractional_real : listRule27_complexCoefficients.HoldsF .real := listRule27_complexCoefficients_linear Laws.real

theorem listRule27_complexCoefficients_fractional_complex : listRule27_complexCoefficients.HoldsF .complex := listRule27_complexCoefficients_linear Laws.complex

end OSR.Rubi.S1_2_2_2
