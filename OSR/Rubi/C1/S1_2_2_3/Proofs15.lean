module

public import OSR.Rubi.C1.S1_2_2_3.Stated6
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_2_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule68_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule68_complexCoefficients.conditions rule68_complexCoefficients.body rule68_complexCoefficients.result rule68_complexCoefficients.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule68_complexCoefficients, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H9, H10⟩ := hF
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn2 : (b) ^ 2 - 4 * (a) * (c) ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hr1 : a + b * x ^ 2 + c
      * x ^ 4 ≠ 0 := L.radicand_quartic (a := a) (b := b) (c := c) (f := fun y => a + b
      * y ^ 2 + c * y ^ 4)
      (hN.mono fun y hy => by
      obtain ⟨H, _⟩ := hy
      exact H) (fun y => by ring) H4 hn2
  have hn3 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne H9 hr1)) (H10)
  refine ⟨⟨⟨H9, hn3⟩, H9, (L.root_ne H9 hr1)⟩, ⟨pow_ne_zero _ (H8), pow_ne_zero _ (H8)⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne H9 hr1)
  have hs1 := L.root_sq _ H9
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule68_complexCoefficients_fractional_real : rule68_complexCoefficients.HoldsF .real := rule68_complexCoefficients_linear NearLaws.real

theorem rule68_complexCoefficients_fractional_complex : rule68_complexCoefficients.HoldsF .complex := rule68_complexCoefficients_linear NearLaws.complex

theorem rule69_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule69_complexCoefficients.conditions rule69_complexCoefficients.body rule69_complexCoefficients.result rule69_complexCoefficients.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule69_complexCoefficients, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H7, H8⟩ := hF
  have hr1 : a + c * x ^ 4 ≠ 0 := L.radicand_pow (a := a) (b := c) 3 (f := fun y => a + c * y ^ 4)
      (hN.mono fun y hy => by
      obtain ⟨H, _⟩ := hy
      exact H) (fun y => by ring) H3 H4
  have hn1 : (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 = I.root (a + c * x ^ 4) 2 * (d + e
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne H7 hr1)) (H8)
  refine ⟨⟨⟨H7, hn1⟩, H7, (L.root_ne H7 hr1)⟩, ⟨pow_ne_zero _ (H6), pow_ne_zero _ (H6)⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne H7 hr1)
  have hs1 := L.root_sq _ H7
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  obtain rfl : a = -(c * x ^ 4) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule69_complexCoefficients_fractional_real : rule69_complexCoefficients.HoldsF .real := rule69_complexCoefficients_linear NearLaws.real

theorem rule69_complexCoefficients_fractional_complex : rule69_complexCoefficients.HoldsF .complex := rule69_complexCoefficients_linear NearLaws.complex

theorem rule75_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule75_complexCoefficients.conditions rule75_complexCoefficients.body rule75_complexCoefficients.result rule75_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule75_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, ⟨k1, hi1⟩, -, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨H10, H11⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H10 (by push_cast; ring)
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ k1 = (a + b * x ^ 2 + c * x ^ 4) ^ k1 := rfl
  have hp1 := L.half_pow (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * (a + b
      * x ^ 2 + c * x ^ 4) ^ k1) k1 H10
      (by ring) (by rw [hb1])
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hz1 : (a * e ^ 2 - b * d * e + c * d ^ 2) ^ (k1 + 1) = (a * e ^ 2 - b * d * e + c
      * d ^ 2) ^ k1 * (a * e ^ 2 - b * d * e + c
      * d ^ 2) := zpow_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := (k1 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 * (a * e ^ 2 - b * d * e + c
      * d ^ 2)) (k1 + 1) (H2)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, hz1])
  have hz2 : e ^ (2 * k1 + 2) = (e ^ k1) ^ 2
      * e ^ 2 := zpow_shift (n := k1) H9 2 2 (by ring) (by simp only [zpow_ofNat])
  have hp3 := L.int_pow (v := e) (e := 2 * ((k1 : 𝕜) + 1 / 2) + 1) (r := (e ^ k1) ^ 2 * e ^ 2) (2
      * k1 + 2) (H9)
      (by push_cast; ring) (hz2)
  have hz3 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 + 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4) := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b * x ^ 2 + c
      * x ^ 4)) (k1 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H10))) (H11)
  refine ⟨⟨⟨hr1, hn2⟩, ⟨hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H10))⟩, ⟨⟨hp3.1, hp4.1⟩, hp2.1⟩,
      H11⟩, ⟨⟨hp2.1, hp3.1, mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H9))) (pow_ne_zero _ (H9))⟩, hp3.1, mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H9))) (pow_ne_zero _ (H9))⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H9)
  have hx2 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H10))
  have hs1 := L.root_sq _ hr1
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X2 at *
  generalize (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule75_complexCoefficients_fractional_real : rule75_complexCoefficients.HoldsF .real := rule75_complexCoefficients_linear Laws.real

theorem rule75_complexCoefficients_fractional_complex : rule75_complexCoefficients.HoldsF .complex := rule75_complexCoefficients_linear Laws.complex

theorem rule76_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule76_complexCoefficients.conditions rule76_complexCoefficients.body rule76_complexCoefficients.result rule76_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule76_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, ⟨k1, hi1⟩, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : p = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨H8, H9⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H8 (by push_cast; ring)
  have hb1 : (a + c * x ^ 4) ^ k1 = (a + c * x ^ 4) ^ k1 := rfl
  have hp1 := L.half_pow (v := a + c * x ^ 4) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * (a + c * x ^ 4) ^ k1) k1 H8
      (by ring) (by rw [hb1])
  have hn1 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hz1 : (a * e ^ 2 + c * d ^ 2) ^ (k1 + 1) = (a * e ^ 2 + c * d ^ 2) ^ k1 * (a * e ^ 2 + c
      * d ^ 2) := zpow_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := c * d ^ 2 + a * e ^ 2) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := (a
      * e ^ 2 + c * d ^ 2) ^ k1 * (a * e ^ 2 + c * d ^ 2)) (k1 + 1) (H1)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, hz1])
  have hz2 : e ^ (2 * k1 + 2) = (e ^ k1) ^ 2
      * e ^ 2 := zpow_shift (n := k1) H7 2 2 (by ring) (by simp only [zpow_ofNat])
  have hp3 := L.int_pow (v := e) (e := 2 * ((k1 : 𝕜) + 1 / 2) + 1) (r := (e ^ k1) ^ 2 * e ^ 2) (2
      * k1 + 2) (H7)
      (by push_cast; ring) (hz2)
  have hz3 : (a + c * x ^ 4) ^ (k1 + 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4) := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := a + c * x ^ 4) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := (a + c
      * x ^ 4) ^ k1 * (a + c * x ^ 4)) (k1 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 = I.root (a + c * x ^ 4) 2 * (d + e
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H8))) (H9)
  refine ⟨⟨⟨hr1, hn2⟩, ⟨hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H8))⟩, ⟨⟨hp3.1, hp4.1⟩, hp2.1⟩, H9⟩,
      ⟨⟨hp2.1, hp3.1, mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H7))) (pow_ne_zero _ (H7))⟩,
      hp3.1, mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H7))) (pow_ne_zero _ (H7))⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H7)
  have hx2 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H8))
  have hs1 := L.root_sq _ hr1
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize (a + c * x ^ 4) ^ k1 = X2 at *
  generalize (a * e ^ 2 + c * d ^ 2) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  obtain rfl : a = -(c * x ^ 4) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule76_complexCoefficients_fractional_real : rule76_complexCoefficients.HoldsF .real := rule76_complexCoefficients_linear Laws.real

theorem rule76_complexCoefficients_fractional_complex : rule76_complexCoefficients.HoldsF .complex := rule76_complexCoefficients_linear Laws.complex

theorem rule92_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule92_complexCoefficients.conditions rule92_complexCoefficients.body rule92_complexCoefficients.result rule92_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule92_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, ⟨k1, hi1⟩, -, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨H9, H10⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H9 (by ring)
  have hz1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := hz1
  have hp1 := L.half_pow (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * ((a + b
      * x ^ 2 + c * x ^ 4) ^ k1 * (a + b * x ^ 2 + c * x ^ 4)⁻¹)) (k1 - 1) H9
      (by push_cast; ring) (by rw [hb1])
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hp2 := L.int_pow (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := (k1 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1) k1 (H2)
      (by ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, ])
  have hz2 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_shift (n := k1) H8 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.int_pow (v := e) (e := 2 * ((k1 : 𝕜) - 1 / 2) + 1) (r := (e ^ k1) ^ 2) (2 * k1) (H8)
      (by push_cast; ring) (hz2)
  have hz3 : (a * e ^ 2 - b * d * e + c * d ^ 2) ^ (-k1) = ((a * e ^ 2 - b * d * e + c
      * d ^ 2) ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.int_pow (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := -1
      * ((k1 : 𝕜) - 1 / 2) + -1 * 1 * 2⁻¹) (r := ((a * e ^ 2 - b * d * e + c
      * d ^ 2) ^ k1)⁻¹) (-k1) (H2)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, hz3])
  have hz4 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H8 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.int_pow (v := e) (e := -2 * ((k1 : 𝕜) - 1 / 2) + -1
      * 1) (r := ((e ^ k1) ^ 2)⁻¹) (-(2 * k1)) (H8)
      (by push_cast; ring) (hz4)
  have hz5 : (a + b * x ^ 2 + c * x ^ 4) ^ (-k1) = ((a + b * x ^ 2 + c
      * x ^ 4) ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.int_pow (v := a + b * x ^ 2 + c * x ^ 4) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((a + b * x ^ 2 + c * x ^ 4) ^ k1)⁻¹) (-k1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (hz5)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H9))) (H10)
  refine ⟨⟨⟨hr1, hn2⟩, hp1.1, ⟨hp4.1, hp5.1, hp6.1⟩, H10⟩, ⟨⟨hp2.1, hp3.1,
      pow_ne_zero _ ((zpow_ne_zero k1 H8))⟩, hp2.1⟩, ?_⟩
  have hx1 : (a + b * x ^ 2 + c * x ^ 4) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  have hx2 : (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H8)
  have hx4 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H9))
  have hx5 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hs1 := L.root_sq _ hr1
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X2 at *
  generalize (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  generalize eD2 : (-(b * x ^ 2) - c * x ^ 4 + X1 ^ 2) + b * x ^ 2 + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule92_complexCoefficients_fractional_real : rule92_complexCoefficients.HoldsF .real := rule92_complexCoefficients_linear Laws.real

theorem rule92_complexCoefficients_fractional_complex : rule92_complexCoefficients.HoldsF .complex := rule92_complexCoefficients_linear Laws.complex

theorem rule93_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule93_complexCoefficients.conditions rule93_complexCoefficients.body rule93_complexCoefficients.result rule93_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule93_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, ⟨k1, hi1⟩, -, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨H7, H8⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H7 (by ring)
  have hz1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹ := hz1
  have hp1 := L.half_pow (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * ((a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹)) (k1 - 1) H7
      (by push_cast; ring) (by rw [hb1])
  have hn1 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp2 := L.int_pow (v := c * d ^ 2 + a * e ^ 2) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (a
      * e ^ 2 + c * d ^ 2) ^ k1) k1 (H1)
      (by ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, ])
  have hz2 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_shift (n := k1) H6 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.int_pow (v := e) (e := 2 * ((k1 : 𝕜) - 1 / 2) + 1) (r := (e ^ k1) ^ 2) (2 * k1) (H6)
      (by push_cast; ring) (hz2)
  have hz3 : (a * e ^ 2 + c * d ^ 2) ^ (-k1) = ((a * e ^ 2 + c
      * d ^ 2) ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.int_pow (v := c * d ^ 2 + a * e ^ 2) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((a * e ^ 2 + c * d ^ 2) ^ k1)⁻¹) (-k1) (H1)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, hz3])
  have hz4 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H6 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.int_pow (v := e) (e := -2 * ((k1 : 𝕜) - 1 / 2) + -1
      * 1) (r := ((e ^ k1) ^ 2)⁻¹) (-(2 * k1)) (H6)
      (by push_cast; ring) (hz4)
  have hz5 : (a + c * x ^ 4) ^ (-k1) = ((a + c
      * x ^ 4) ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.int_pow (v := a + c * x ^ 4) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((a + c * x ^ 4) ^ k1)⁻¹) (-k1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz5)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 = I.root (a + c * x ^ 4) 2 * (d + e
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H7))) (H8)
  refine ⟨⟨⟨hr1, hn2⟩, hp1.1, ⟨hp4.1, hp5.1, hp6.1⟩, H8⟩, ⟨⟨hp2.1, hp3.1,
      pow_ne_zero _ ((zpow_ne_zero k1 H6))⟩, hp2.1⟩, ?_⟩
  have hx1 : (a + c * x ^ 4) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H7))
  have hx2 : (a * e ^ 2 + c * d ^ 2) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
  have hx4 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H7))
  have hx5 : a + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hs1 := L.root_sq _ hr1
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize (a + c * x ^ 4) ^ k1 = X2 at *
  generalize (a * e ^ 2 + c * d ^ 2) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  obtain rfl : a = -(c * x ^ 4) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  generalize eD2 : (-(c * x ^ 4) + X1 ^ 2) + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule93_complexCoefficients_fractional_real : rule93_complexCoefficients.HoldsF .real := rule93_complexCoefficients_linear Laws.real

theorem rule93_complexCoefficients_fractional_complex : rule93_complexCoefficients.HoldsF .complex := rule93_complexCoefficients_linear Laws.complex

end OSR.Rubi.S1_2_2_3
