module

public import OSR.Rubi.C7.S7_3_4.Stated6
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S7_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule115_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule115_complexCoefficients.conditions rule115_complexCoefficients.body rule115_complexCoefficients.result rule115_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule115_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, ⟨H5, Hr⟩, -⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hn1 : a + I.fn .arctanh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hp1 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, ])
  simp only [hp1.2]
  have hq_1 : d * I.root (-1 * e * d⁻¹) 2 ^ 2 = -e := by
    rw [L.root_sq _ Hr]; field_simp
  have hn2 : x * I.root (-1 * e * d⁻¹) 2 - 1 ≠ 0 := fun h => H8 (by
    linear_combination (d ^ 2 * (x * I.root (-1 * e * d⁻¹) 2 - 1) * (x * I.root (-1 * e
        * d⁻¹) 2 + 1) ^ 2) * h + -(x ^ 2 * (d * x ^ 2 * I.root (-1 * e * d⁻¹) 2 ^ 2 - 2 * d - e
        * x ^ 2)) * hq_1)
  have hn3 : (1 + -1 * I.root (-1 * e * d⁻¹) 2 * x) ^ 2 ≠ 0 := by
    rw [show (1 + -1 * I.root (-1 * e * d⁻¹) 2 * x) ^ 2 = (x * I.root (-1 * e
        * d⁻¹) 2 - 1) ^ 2 by ring]
    exact pow_ne_zero _ hn2
  have hn4 : x * I.root (-1 * e * d⁻¹) 2 + 1 ≠ 0 := fun h => H8 (by
    linear_combination (d ^ 2 * (x * I.root (-1 * e * d⁻¹) 2 - 1) ^ 2 * (x * I.root (-1 * e
        * d⁻¹) 2 + 1)) * h + -(x ^ 2 * (d * x ^ 2 * I.root (-1 * e * d⁻¹) 2 ^ 2 - 2 * d - e
        * x ^ 2)) * hq_1)
  have hn5 : (1 + I.root (-1 * e * d⁻¹) 2 * x) ^ 2 ≠ 0 := by
    rw [show (1 + I.root (-1 * e * d⁻¹) 2 * x) ^ 2 = (x * I.root (-1 * e * d⁻¹) 2 + 1) ^ 2 by ring]
    exact pow_ne_zero _ hn4
  have hn6 : 4 * d ^ 2 * I.root (-1 * e * d⁻¹) 2 ≠ 0 := by
    rw [show 4 * d ^ 2 * I.root (-1 * e * d⁻¹) 2 = 4 * I.root (-1 * e * d⁻¹) 2 * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (inv_ne_zero (H3)))))) (pow_ne_zero _ H3)
  refine ⟨⟨⟨⟨H6, hp1.1⟩, ⟨H3, Hr⟩, hn3⟩, ⟨H6, hp1.1⟩, ⟨H3,
      Hr⟩, hn5⟩, ⟨⟨⟨H3, Hr⟩, hn6⟩, ⟨H3,
      Hr⟩, hn6⟩, ?_⟩
  have hx1 : (a + I.fn .arctanh (c * x) * b) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx2 : I.root (-1 * e
      * d⁻¹) 2 ≠ 0 := (L.root_ne Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (inv_ne_zero (H3))))
  have hn7 : 1 + -1 * I.root (-1 * e * d⁻¹) 2 * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn8 : 1 + I.root (-1 * e * d⁻¹) 2 * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn9 : d + e * x ^ 2 ≠ 0 := fun h => H8 (by linear_combination (d + e * x ^ 2) * h)
  have hn10 : d + e * x ^ 2 ≠ 0 := fun h => hn9 (by linear_combination h)
  have hs1 : d * I.root (-1 * e * d⁻¹) 2 ^ 2 = -e := by
    rw [L.root_sq _ Hr]; field_simp
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize (a + X1 * b) ^ k1 = X2 at *
  generalize I.root (-1 * e * d⁻¹) 2 = X3 at *
  obtain rfl : e = -(d * X3 ^ 2) := by linear_combination hs1
  generalize eD1 : 1 + -1 * X3 * x = D1 at *
  generalize eD2 : 1 + X3 * x = D2 at *
  generalize eD3 : d + (-(d * X3 ^ 2)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule115_complexCoefficients_fractional_real : rule115_complexCoefficients.HoldsF .real := rule115_complexCoefficients_linear Laws.real

theorem rule115_complexCoefficients_fractional_complex : rule115_complexCoefficients.HoldsF .complex := rule115_complexCoefficients_linear Laws.complex

theorem rule116_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule116_complexCoefficients.conditions rule116_complexCoefficients.body rule116_complexCoefficients.result rule116_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule116_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, ⟨H5, Hr⟩, -⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hn1 : a + I.fn .arctanh (c * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp1 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)⁻¹) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (c * x)⁻¹
      * b) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x)⁻¹ = (a + I.fn .arctanh (c * x)⁻¹ * b) by ring, ])
  simp only [hp1.2]
  have hq_1 : d * I.root (-1 * e * d⁻¹) 2 ^ 2 = -e := by
    rw [L.root_sq _ Hr]; field_simp
  have hn2 : x * I.root (-1 * e * d⁻¹) 2 - 1 ≠ 0 := fun h => H9 (by
    linear_combination (d ^ 2 * (x * I.root (-1 * e * d⁻¹) 2 - 1) * (x * I.root (-1 * e
        * d⁻¹) 2 + 1) ^ 2) * h + -(x ^ 2 * (d * x ^ 2 * I.root (-1 * e * d⁻¹) 2 ^ 2 - 2 * d - e
        * x ^ 2)) * hq_1)
  have hn3 : (1 + -1 * I.root (-1 * e * d⁻¹) 2 * x) ^ 2 ≠ 0 := by
    rw [show (1 + -1 * I.root (-1 * e * d⁻¹) 2 * x) ^ 2 = (x * I.root (-1 * e
        * d⁻¹) 2 - 1) ^ 2 by ring]
    exact pow_ne_zero _ hn2
  have hn4 : x * I.root (-1 * e * d⁻¹) 2 + 1 ≠ 0 := fun h => H9 (by
    linear_combination (d ^ 2 * (x * I.root (-1 * e * d⁻¹) 2 - 1) ^ 2 * (x * I.root (-1 * e
        * d⁻¹) 2 + 1)) * h + -(x ^ 2 * (d * x ^ 2 * I.root (-1 * e * d⁻¹) 2 ^ 2 - 2 * d - e
        * x ^ 2)) * hq_1)
  have hn5 : (1 + I.root (-1 * e * d⁻¹) 2 * x) ^ 2 ≠ 0 := by
    rw [show (1 + I.root (-1 * e * d⁻¹) 2 * x) ^ 2 = (x * I.root (-1 * e * d⁻¹) 2 + 1) ^ 2 by ring]
    exact pow_ne_zero _ hn4
  have hn6 : 4 * d ^ 2 * I.root (-1 * e * d⁻¹) 2 ≠ 0 := by
    rw [show 4 * d ^ 2 * I.root (-1 * e * d⁻¹) 2 = 4 * I.root (-1 * e * d⁻¹) 2 * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (inv_ne_zero (H3)))))) (pow_ne_zero _ H3)
  refine ⟨⟨⟨⟨⟨H6, H7⟩, hp1.1⟩, ⟨H3, Hr⟩, hn3⟩, ⟨⟨H6, H7⟩, hp1.1⟩, ⟨H3,
      Hr⟩, hn5⟩, ⟨⟨⟨H3, Hr⟩, hn6⟩, ⟨H3,
      Hr⟩, hn6⟩, ?_⟩
  have hx1 : (a + I.fn .arctanh (c * x)⁻¹ * b) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx2 : I.root (-1 * e
      * d⁻¹) 2 ≠ 0 := (L.root_ne Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (inv_ne_zero (H3))))
  have hn7 : 1 + -1 * I.root (-1 * e * d⁻¹) 2 * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn8 : 1 + I.root (-1 * e * d⁻¹) 2 * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn9 : d + e * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination (d + e * x ^ 2) * h)
  have hn10 : d + e * x ^ 2 ≠ 0 := fun h => hn9 (by linear_combination h)
  have hs1 : d * I.root (-1 * e * d⁻¹) 2 ^ 2 = -e := by
    rw [L.root_sq _ Hr]; field_simp
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize (a + X1 * b) ^ k1 = X2 at *
  generalize I.root (-1 * e * d⁻¹) 2 = X3 at *
  obtain rfl : e = -(d * X3 ^ 2) := by linear_combination hs1
  generalize eD1 : 1 + -1 * X3 * x = D1 at *
  generalize eD2 : 1 + X3 * x = D2 at *
  generalize eD3 : d + (-(d * X3 ^ 2)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule116_complexCoefficients_fractional_real : rule116_complexCoefficients.HoldsF .real := rule116_complexCoefficients_linear Laws.real

theorem rule116_complexCoefficients_fractional_complex : rule116_complexCoefficients.HoldsF .complex := rule116_complexCoefficients_linear Laws.complex

end OSR.Rubi.S7_3_4
