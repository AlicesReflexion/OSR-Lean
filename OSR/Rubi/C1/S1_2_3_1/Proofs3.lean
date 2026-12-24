module

public import OSR.Rubi.C1.S1_2_3_1.Proofs
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.1: proofs for every exponent -/

namespace OSR.Rubi.S1_2_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.reduction (derivative% rule1) rfl (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
      Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
      Int.cast_one, Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, Ho1, ⟨k1, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hz1 : P.pow x n ^ (2 * k1) = (P.pow x n ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow_ne H5) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := x) (e := 2 * n * (k1 : 𝕜)) (r := (P.pow x n ^ k1) ^ 2) (2 * k1) 0 H5 rfl
      (by push_cast; ring) (by rw [hz1] <;> simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := -2 * n) (r := (P.pow x n ^ 2)⁻¹) (-2) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H7 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H7)
      (by linear_combination h)
  have hp5 := L.int_pow (v := a + b * P.pow x n + c * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r :=
      (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n * b + a) by
          ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H5)
  have hn2 : c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ ≠ 0 := by
    rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ = ((P.pow x n ^ 2 * c + P.pow x n * b +
        a)) / (P.pow x n ^ 2) by (generalize P.pow x n = X1 at *; field_simp)]
    exact div_ne_zero (hn1) (pow_ne_zero _ (L.pow_ne H5))
  have hz2 : P.pow x n ^ (-(2 * k1)) = ((P.pow x n ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1)
      (L.pow_ne H5) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp6 := L.int_pow (v := c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹) (e := (k1 : 𝕜)) (r :=
      (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ k1 * ((P.pow x n ^ k1) ^ 2)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ =
          (P.pow x n ^ 2 * c + P.pow x n * b + a) * P.pow x n ^ (-2 : ℤ) by
          (generalize P.pow x n = X1 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x n), show
            (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2])
  simp only [hp5.2, hp6.2]
  refine ⟨⟨hp2.1, ⟨hp3.1, hp4.1⟩, hp6.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H5))
  generalize P.pow x n = X1 at *
  generalize X1 ^ k1 = X2 at *
  generalize (X1 ^ 2 * c + X1 * b + a) ^ k1 = X3 at *
  field_simp

theorem rule1_fractional_real : rule1.HoldsF .real := rule1_reduction Laws.real

theorem rule1_fractional_complex : rule1.HoldsF .complex := rule1_reduction Laws.complex

theorem listRule1_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule1.conditions listRule1.body listRule1.result
        listRule1.integrals := by
  refine L.reduction (derivative% listRule1) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
      and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, Ho1, k1, rfl⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H1 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hz1 : P.pow x n ^ (2 * k1) = (P.pow x n ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow_ne H1) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := x) (e := 2 * n * (k1 : 𝕜)) (r := (P.pow x n ^ k1) ^ 2) (2 * k1) 0 H1 rfl
      (by push_cast; ring) (by rw [hz1] <;> simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := -2 * n) (r := (P.pow x n ^ 2)⁻¹) (-2) 0 H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H3 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H3)
      (by linear_combination h)
  have hp5 := L.int_pow (v := a + b * P.pow x n + c * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r :=
      (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H3)
      (by ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n * b + a) by
          ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H1)
  have hn2 : c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ ≠ 0 := by
    rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ = ((P.pow x n ^ 2 * c + P.pow x n * b +
        a)) / (P.pow x n ^ 2) by (generalize P.pow x n = X1 at *; field_simp)]
    exact div_ne_zero (hn1) (pow_ne_zero _ (L.pow_ne H1))
  have hz2 : P.pow x n ^ (-(2 * k1)) = ((P.pow x n ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1)
      (L.pow_ne H1) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp6 := L.int_pow (v := c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹) (e := (k1 : 𝕜)) (r :=
      (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ k1 * ((P.pow x n ^ k1) ^ 2)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ =
          (P.pow x n ^ 2 * c + P.pow x n * b + a) * P.pow x n ^ (-2 : ℤ) by
          (generalize P.pow x n = X1 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x n), show
            (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2])
  simp only [hp5.2, hp6.2]
  refine ⟨⟨hp2.1, ⟨hp3.1, hp4.1⟩, hp6.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H1))
  generalize P.pow x n = X1 at *
  generalize X1 ^ k1 = X2 at *
  generalize (X1 ^ 2 * c + X1 * b + a) ^ k1 = X3 at *
  field_simp

theorem listRule1_fractional_real : listRule1.HoldsF .real := listRule1_reduction Laws.real

theorem listRule1_fractional_complex : listRule1.HoldsF .complex := listRule1_reduction Laws.complex

end OSR.Rubi.S1_2_3_1
