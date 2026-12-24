module

public import OSR.Rubi.C1.S1_1_2_5.Stated5
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.5: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_1_2_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule36_complexCoefficients_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule36_complexCoefficients.conditions rule36_complexCoefficients.body rule36_complexCoefficients.result rule36_complexCoefficients.integrals := by
  refine L.reduction_near (derivative% rule36_complexCoefficients) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule36_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hn1 : 0 ^ 2 - 4 * c * d ≠ 0 := by
    rw [show 0 ^ 2 - 4 * c * d = (-4) * c * d by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)
  have hn2 : c + d * x ^ 2 ≠ 0 := fun h => E.quadratic c 0 d x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp1 := L.half_pow (v := c + d * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (c + d * x ^ 2) 2
      * (c + d * x ^ 2)) 1 (L.root_pow _ _ H8 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn4 : I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) * I.root (e + f
        * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 * (c + d * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H8 hn3)) (H10)) (hn2)
  have hn5 : 0 ^ 2 - 4 * a * b ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * b = (-4) * a * b by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)
  have hn6 : a + b * x ^ 2 ≠ 0 := fun h => E.quadratic a 0 b x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) hn5
          (by linear_combination 1 * h)
  have hn7 : a + b * x ^ 2 ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn8 : I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
      * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 = I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H7 hn7)) ((L.root_ne H8 hn3))) (H10)
  have hn9 : I.root (a + b * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (e + f * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne H7 hn7)) (H10)
  have hn10 : 2 * f * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show 2 * f * I.root (c + d * x ^ 2) 2 = 2 * f * I.root (c + d * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) ((L.root_ne H8 hn3))
  have hn11 := L.of_root_ne H9 H10
  have hn12 : e + f * x ^ 2 ≠ 0 := fun h => hn11 (by linear_combination h)
  refine ⟨⟨⟨H7, ⟨Or.inr hp1.1, H9⟩, hn4⟩, ⟨⟨⟨H7, H8⟩, H9⟩, hn8⟩, H8, ⟨H7, H9⟩, hn9⟩, ⟨⟨⟨⟨⟨⟨H7, H9⟩,
      H8, hn10⟩, mul_ne_zero (by norm_num) (H6)⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H6)⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H6)⟩, ⟨fun _ => hn7, fun _ => hn12⟩,
      fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne H7 hn7)
  have hx2 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne H8 hn3)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H9
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (a + b * x ^ 2) 2 = X2 at *
  generalize I.root (e + f * x ^ 2) 2 = X3 at *
  obtain rfl : c = -(d * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : e = -(f * x ^ 2) + X3 ^ 2 := by linear_combination -hs3
  generalize eD1 : (-(b * x ^ 2) + X2 ^ 2) + b * x ^ 2 = D1 at *
  generalize eD2 : (-(f * x ^ 2) + X3 ^ 2) + f * x ^ 2 = D2 at *
  generalize eD3 : (-(d * x ^ 2) + X1 ^ 2) + d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule36_complexCoefficients_fractional_real : rule36_complexCoefficients.HoldsF .real := rule36_complexCoefficients_reduction Laws.real .real

theorem rule36_complexCoefficients_fractional_complex : rule36_complexCoefficients.HoldsF .complex := rule36_complexCoefficients_reduction Laws.complex .complex

theorem rule37_complexCoefficients_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule37_complexCoefficients.conditions rule37_complexCoefficients.body rule37_complexCoefficients.result rule37_complexCoefficients.integrals := by
  refine L.reduction_near (derivative% rule37_complexCoefficients) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule37_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hn1 : 0 ^ 2 - 4 * e * f ≠ 0 := by
    rw [show 0 ^ 2 - 4 * e * f = (-4) * e * f by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6)
  have hn2 : e + f * x ^ 2 ≠ 0 := fun h => E.quadratic e 0 f x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1) hn1
          (by linear_combination 1 * h)
  have hn3 : e + f * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp1 := L.half_pow (v := e + f * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (e + f * x ^ 2) 2
      * (e + f * x ^ 2)) 1 (L.root_pow _ _ H9 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn4 : 0 ^ 2 - 4 * a * b ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * b = (-4) * a * b by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)
  have hn5 : a + b * x ^ 2 ≠ 0 := fun h => E.quadratic a 0 b x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) hn4
          (by linear_combination 1 * h)
  have hn6 : a + b * x ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (a + b * x ^ 2) 2 * (I.root (e + f * x ^ 2) 2 * (e + f * x ^ 2)) ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * (I.root (e + f * x ^ 2) 2 * (e + f
        * x ^ 2)) = I.root (a + b * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 * (e + f * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H7 hn6)) (H10)) (hn2)
  have hn8 : 0 ^ 2 - 4 * c * d ≠ 0 := by
    rw [show 0 ^ 2 - 4 * c * d = (-4) * c * d by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)
  have hn9 : c + d * x ^ 2 ≠ 0 := fun h => E.quadratic c 0 d x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn8
          (by linear_combination 1 * h)
  have hn10 : c + d * x ^ 2 ≠ 0 := fun h => hn9 (by linear_combination h)
  have hn11 : I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
      * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 = I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H7 hn6)) ((L.root_ne H8 hn10))) (H10)
  have hn12 : I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne H7 hn6)) ((L.root_ne H8 hn10))
  refine ⟨⟨⟨H8, ⟨H7, Or.inr hp1.1⟩, hn7⟩, ⟨⟨⟨H7, H8⟩, H9⟩, hn11⟩, H9, ⟨H7, H8⟩, hn12⟩, ⟨⟨⟨⟨⟨⟨H7,
      H8⟩, H9, mul_ne_zero (by norm_num) (H10)⟩, mul_ne_zero (by norm_num) (H6)⟩,
      mul_ne_zero (by norm_num) (pow_ne_zero _ (H6))⟩,
      mul_ne_zero (by norm_num) (pow_ne_zero _ (H6))⟩, ⟨fun _ => hn6, fun _ => hn10⟩,
      fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne H7 hn6)
  have hx2 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne H8 hn10)
  have hs1 := L.root_sq _ H9
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H8
  generalize I.root (e + f * x ^ 2) 2 = X1 at *
  generalize I.root (a + b * x ^ 2) 2 = X2 at *
  generalize I.root (c + d * x ^ 2) 2 = X3 at *
  obtain rfl : e = -(f * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : c = -(d * x ^ 2) + X3 ^ 2 := by linear_combination -hs3
  generalize eD1 : (-(b * x ^ 2) + X2 ^ 2) + b * x ^ 2 = D1 at *
  generalize eD2 : (-(d * x ^ 2) + X3 ^ 2) + d * x ^ 2 = D2 at *
  generalize eD3 : (-(f * x ^ 2) + X1 ^ 2) + f * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule37_complexCoefficients_fractional_real : rule37_complexCoefficients.HoldsF .real := rule37_complexCoefficients_reduction Laws.real .real

theorem rule37_complexCoefficients_fractional_complex : rule37_complexCoefficients.HoldsF .complex := rule37_complexCoefficients_reduction Laws.complex .complex

end OSR.Rubi.S1_1_2_5
