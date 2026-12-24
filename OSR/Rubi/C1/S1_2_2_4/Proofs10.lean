module

public import OSR.Rubi.C1.S1_2_2_4.Stated4
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_2_2_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule75_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule75_complexCoefficients.conditions rule75_complexCoefficients.body rule75_complexCoefficients.result rule75_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule75_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d,
      env "e" = e at *
  obtain ⟨H1, ⟨k1, hi1⟩, -, ⟨k2, hi2⟩, -, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : m = 2 * (k2 : 𝕜) := by linear_combination 2 * hi2
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hz1 : x ^ (2 * k2) = (x ^ k2) ^ 2 := zpow_shift (n := k2) (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.int_pow (v := x) (e := 2 * (k2 : 𝕜)) (r := (x ^ k2) ^ 2) (2
      * k2) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (hz1)
  have hr1 := L.root_of_half _ _ k1 H11 (by ring)
  have hz2 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := hz2
  have hp2 := L.half_pow (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * ((a + b
      * x ^ 2 + c * x ^ 4) ^ k1 * (a + b * x ^ 2 + c * x ^ 4)⁻¹)) (k1 - 1) H11
      (by push_cast; ring) (by rw [hb1])
  have hz3 : e ^ (-k2) = (e ^ k2)⁻¹ := zpow_shift (n := k2) H8 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := -1 * d * e⁻¹) (e := 2 * (k2 : 𝕜) * 2⁻¹) (r := (-1 : 𝕜) ^ k2
      * d ^ k2 * (e ^ k2)⁻¹) k2 (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (inv_ne_zero (H8)))
      (by ring) (by
      rw [show -1 * d * e⁻¹ = (-1 : 𝕜) * d * e ^ (-1 : ℤ) by (field_simp), mul_zpow, mul_zpow,
          ← zpow_mul e, show (-1 : ℤ) * k2 = -k2 by ring, hz3])
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H9 (by linear_combination h)
  have hp4 := L.int_pow (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := (k1 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1) k1 (H9)
      (by ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, ])
  have hz4 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_shift (n := k1) H8 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.int_pow (v := e) (e := 2 * ((k1 : 𝕜) - 1 / 2) + 1) (r := (e ^ k1) ^ 2) (2 * k1) (H8)
      (by push_cast; ring) (hz4)
  have hz5 : (-1 : 𝕜) ^ (-k2) = ((-1 : 𝕜) ^ k2)⁻¹ := zpow_shift (n := k2) (by norm_num) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz6 : d ^ (-k2) = (d ^ k2)⁻¹ := zpow_shift (n := k2) H7 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.int_pow (v := -1 * d * e⁻¹) (e := -1 * (2 * (k2 : 𝕜))
      * 2⁻¹) (r := ((-1 : 𝕜) ^ k2)⁻¹ * (d ^ k2)⁻¹
      * e ^ k2) (-k2) (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (inv_ne_zero (H8)))
      (by push_cast; ring) (by
      rw [show -1 * d * e⁻¹ = (-1 : 𝕜) * d * e ^ (-1 : ℤ) by (field_simp), mul_zpow, mul_zpow,
          ← zpow_mul e, show (-1 : ℤ) * (-k2) = k2 by ring, hz5, hz6])
  have hz7 : (a * e ^ 2 - b * d * e + c * d ^ 2) ^ (-k1) = ((a * e ^ 2 - b * d * e + c
      * d ^ 2) ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.int_pow (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := -1
      * ((k1 : 𝕜) - 1 / 2) + -1 * 1 * 2⁻¹) (r := ((a * e ^ 2 - b * d * e + c
      * d ^ 2) ^ k1)⁻¹) (-k1) (H9)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, hz7])
  have hz8 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H8 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.int_pow (v := e) (e := -2 * ((k1 : 𝕜) - 1 / 2) + -1
      * 1) (r := ((e ^ k1) ^ 2)⁻¹) (-(2 * k1)) (H8)
      (by push_cast; ring) (hz8)
  have hz9 : x ^ (-(2 * k2)) = ((x ^ k2) ^ 2)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H10) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp9 := L.int_pow (v := x) (e := -1 * (2 * (k2 : 𝕜))) (r := ((x ^ k2) ^ 2)⁻¹) (-(2
      * k2)) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz9)
  have hz10 : (a + b * x ^ 2 + c * x ^ 4) ^ (-k1) = ((a + b * x ^ 2 + c
      * x ^ 4) ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.int_pow (v := a + b * x ^ 2 + c * x ^ 4) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((a + b * x ^ 2 + c * x ^ 4) ^ k1)⁻¹) (-k1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz10)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H11))) (H12)
  refine ⟨⟨⟨hr1, hn2⟩, ⟨hp1.1, hp2.1⟩, ⟨⟨⟨H8, hp6.1⟩, hp7.1⟩, ⟨hp8.1, hp9.1⟩, hp10.1⟩, H12⟩,
      ⟨⟨⟨⟨H8, hp3.1⟩, hp4.1⟩, hp5.1, pow_ne_zero _ ((zpow_ne_zero k1 H8))⟩, ⟨H8, hp3.1⟩, hp4.1⟩, ?_⟩
  have hx1 : (-1 : 𝕜) ^ k2 ≠ 0 := (zpow_ne_zero k2 (by norm_num))
  have hx2 : (a + b * x ^ 2 + c * x ^ 4) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H11))
  have hx3 : (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : d ^ k2 ≠ 0 := (zpow_ne_zero k2 H7)
  have hx5 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H8)
  have hx6 : e ^ k2 ≠ 0 := (zpow_ne_zero k2 H8)
  have hx7 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H10))
  have hx8 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H11))
  have hx9 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hs1 := L.root_sq _ hr1
  generalize x ^ k2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X3 at *
  generalize (-1 : 𝕜) ^ k2 = X4 at *
  generalize d ^ k2 = X5 at *
  generalize e ^ k2 = X6 at *
  generalize (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 = X7 at *
  generalize e ^ k1 = X8 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  generalize eD2 : (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) + b * x ^ 2 + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule75_complexCoefficients_fractional_real : rule75_complexCoefficients.HoldsF .real := rule75_complexCoefficients_linear Laws.real

theorem rule75_complexCoefficients_fractional_complex : rule75_complexCoefficients.HoldsF .complex := rule75_complexCoefficients_linear Laws.complex

theorem rule76_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule76_complexCoefficients.conditions rule76_complexCoefficients.body rule76_complexCoefficients.result rule76_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule76_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, hi1⟩, -, ⟨k2, hi2⟩, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : m = 2 * (k2 : 𝕜) := by linear_combination 2 * hi2
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hz1 : x ^ (2 * k2) = (x ^ k2) ^ 2 := zpow_shift (n := k2) (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.int_pow (v := x) (e := 2 * (k2 : 𝕜)) (r := (x ^ k2) ^ 2) (2
      * k2) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hr1 := L.root_of_half _ _ k1 H10 (by ring)
  have hz2 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹ := hz2
  have hp2 := L.half_pow (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * ((a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹)) (k1 - 1) H10
      (by push_cast; ring) (by rw [hb1])
  have hz3 : e ^ (-k2) = (e ^ k2)⁻¹ := zpow_shift (n := k2) H7 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := -1 * d * e⁻¹) (e := 2 * (k2 : 𝕜) * 2⁻¹) (r := (-1 : 𝕜) ^ k2
      * d ^ k2 * (e ^ k2)⁻¹) k2 (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (inv_ne_zero (H7)))
      (by ring) (by
      rw [show -1 * d * e⁻¹ = (-1 : 𝕜) * d * e ^ (-1 : ℤ) by (field_simp), mul_zpow, mul_zpow,
          ← zpow_mul e, show (-1 : ℤ) * k2 = -k2 by ring, hz3])
  have hn1 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H8 (by linear_combination h)
  have hp4 := L.int_pow (v := c * d ^ 2 + a * e ^ 2) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (a
      * e ^ 2 + c * d ^ 2) ^ k1) k1 (H8)
      (by ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, ])
  have hz4 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_shift (n := k1) H7 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.int_pow (v := e) (e := 2 * ((k1 : 𝕜) - 1 / 2) + 1) (r := (e ^ k1) ^ 2) (2 * k1) (H7)
      (by push_cast; ring) (hz4)
  have hz5 : (-1 : 𝕜) ^ (-k2) = ((-1 : 𝕜) ^ k2)⁻¹ := zpow_shift (n := k2) (by norm_num) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz6 : d ^ (-k2) = (d ^ k2)⁻¹ := zpow_shift (n := k2) H6 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.int_pow (v := -1 * d * e⁻¹) (e := -1 * (2 * (k2 : 𝕜))
      * 2⁻¹) (r := ((-1 : 𝕜) ^ k2)⁻¹ * (d ^ k2)⁻¹
      * e ^ k2) (-k2) (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (inv_ne_zero (H7)))
      (by push_cast; ring) (by
      rw [show -1 * d * e⁻¹ = (-1 : 𝕜) * d * e ^ (-1 : ℤ) by (field_simp), mul_zpow, mul_zpow,
          ← zpow_mul e, show (-1 : ℤ) * (-k2) = k2 by ring, hz5, hz6])
  have hz7 : (a * e ^ 2 + c * d ^ 2) ^ (-k1) = ((a * e ^ 2 + c
      * d ^ 2) ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.int_pow (v := c * d ^ 2 + a * e ^ 2) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((a * e ^ 2 + c * d ^ 2) ^ k1)⁻¹) (-k1) (H8)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, hz7])
  have hz8 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H7 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.int_pow (v := e) (e := -2 * ((k1 : 𝕜) - 1 / 2) + -1
      * 1) (r := ((e ^ k1) ^ 2)⁻¹) (-(2 * k1)) (H7)
      (by push_cast; ring) (hz8)
  have hz9 : x ^ (-(2 * k2)) = ((x ^ k2) ^ 2)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H9) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp9 := L.int_pow (v := x) (e := -1 * (2 * (k2 : 𝕜))) (r := ((x ^ k2) ^ 2)⁻¹) (-(2
      * k2)) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (hz9)
  have hz10 : (a + c * x ^ 4) ^ (-k1) = ((a + c
      * x ^ 4) ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.int_pow (v := a + c * x ^ 4) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((a + c * x ^ 4) ^ k1)⁻¹) (-k1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz10)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 = I.root (a + c * x ^ 4) 2 * (d + e
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H10))) (H11)
  refine ⟨⟨⟨hr1, hn2⟩, ⟨hp1.1, hp2.1⟩, ⟨⟨⟨H7, hp6.1⟩, hp7.1⟩, ⟨hp8.1, hp9.1⟩, hp10.1⟩, H11⟩,
      ⟨⟨⟨⟨H7, hp3.1⟩, hp4.1⟩, hp5.1, pow_ne_zero _ ((zpow_ne_zero k1 H7))⟩, ⟨H7, hp3.1⟩, hp4.1⟩, ?_⟩
  have hx1 : (-1 : 𝕜) ^ k2 ≠ 0 := (zpow_ne_zero k2 (by norm_num))
  have hx2 : (a + c * x ^ 4) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : (a * e ^ 2 + c * d ^ 2) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : d ^ k2 ≠ 0 := (zpow_ne_zero k2 H6)
  have hx5 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H7)
  have hx6 : e ^ k2 ≠ 0 := (zpow_ne_zero k2 H7)
  have hx7 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H9))
  have hx8 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H10))
  have hx9 : a + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hs1 := L.root_sq _ hr1
  generalize x ^ k2 = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  generalize (a + c * x ^ 4) ^ k1 = X3 at *
  generalize (-1 : 𝕜) ^ k2 = X4 at *
  generalize d ^ k2 = X5 at *
  generalize e ^ k2 = X6 at *
  generalize (a * e ^ 2 + c * d ^ 2) ^ k1 = X7 at *
  generalize e ^ k1 = X8 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  generalize eD2 : (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule76_complexCoefficients_fractional_real : rule76_complexCoefficients.HoldsF .real := rule76_complexCoefficients_linear Laws.real

theorem rule76_complexCoefficients_fractional_complex : rule76_complexCoefficients.HoldsF .complex := rule76_complexCoefficients_linear Laws.complex

theorem rule39_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule39_complexCoefficients.conditions rule39_complexCoefficients.body rule39_complexCoefficients.result rule39_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule39_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨H2, H3, H4, H5, H6, H7, H8, Hr, Hz⟩ := hc
  have H1 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H9, H10⟩ := hF
  have hn1 : 4 * c * (a + b * x ^ 2 + c * x ^ 4) ≠ 0 := by
    rw [show 4 * c * (a + b * x ^ 2 + c * x ^ 4) = 4 * c * (a + b * x ^ 2 + c * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H8)) (H10)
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
  have hn6 : 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 = 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne Hr H1))
  refine ⟨⟨⟨H9, Hr, hn3⟩, H9, Hr, hn5⟩,
      ⟨⟨Hr, hn6⟩, Hr, hn6⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne Hr H1)
  have hs1 := L.root_sq _ Hr
  generalize P.pow (f * x) m = X1 at *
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

theorem rule39_complexCoefficients_fractional_real : rule39_complexCoefficients.HoldsF .real := rule39_complexCoefficients_linear Laws.real

theorem rule39_complexCoefficients_fractional_complex : rule39_complexCoefficients.HoldsF .complex := rule39_complexCoefficients_linear Laws.complex

theorem rule59_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule59_complexCoefficients.conditions rule59_complexCoefficients.body rule59_complexCoefficients.result rule59_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule59_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨H2, H3, H4, H5, H6, H7, H8, H9, Hr, Hz⟩ := hc
  have H1 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : 4 * c * (a + b * x ^ 2 + c * x ^ 4) ≠ 0 := by
    rw [show 4 * c * (a + b * x ^ 2 + c * x ^ 4) = 4 * c * (a + b * x ^ 2 + c * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H9)) (H12)
  have hn2 : b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn3 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn5 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  refine ⟨⟨⟨⟨H10, H11⟩, Hr, hn3⟩, ⟨H10, H11⟩, Hr, hn5⟩,
      ⟨⟨Hr, (L.root_ne Hr H1)⟩,
      Hr, (L.root_ne Hr H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne Hr H1)
  have hs1 := L.root_sq _ Hr
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow (d + e * x ^ 2) q = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X3 + 2 * c * x ^ 2 = D1 at *
  generalize eD2 : b + X3 + 2 * c * x ^ 2 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule59_complexCoefficients_fractional_real : rule59_complexCoefficients.HoldsF .real := rule59_complexCoefficients_linear Laws.real

theorem rule59_complexCoefficients_fractional_complex : rule59_complexCoefficients.HoldsF .complex := rule59_complexCoefficients_linear Laws.complex

end OSR.Rubi.S1_2_2_4
