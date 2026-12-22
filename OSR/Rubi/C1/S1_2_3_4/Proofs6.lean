module

public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_3_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_4

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

end OSR.Rubi.S1_2_3_4

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule83_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule83.conditions listRule83.body listRule83.result listRule83.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule83, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, -, -, -, -, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain ⟨⟨H12, H13, H14⟩, ⟨H15, H16⟩, H17⟩ := hF
  exact ⟨⟨⟨H12, H13, H14⟩, ⟨H13, H16⟩, H17⟩, rfl⟩

theorem listRule83_fractional_real : listRule83.HoldsF .real := listRule83_linear Laws.real

theorem listRule83_fractional_complex : listRule83.HoldsF .complex := listRule83_linear Laws.complex

theorem listRule84_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule84.conditions listRule84.body listRule84.result listRule84.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule84, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, -, -, -, -, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13, H14⟩ := hF
  exact ⟨⟨⟨H10, H11, H12⟩, H13, H14⟩, rfl⟩

theorem listRule84_fractional_real : listRule84.HoldsF .real := listRule84_linear Laws.real

theorem listRule84_fractional_complex : listRule84.HoldsF .complex := listRule84_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule81_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" listRule81.conditions listRule81.body listRule81.result
        listRule81.integrals := by
  refine L.reduction (derivative% listRule81) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule81, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, hi1⟩, Ho1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain ⟨⟨H11, H12⟩, ⟨H13, H14⟩, H15⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n + -1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H15 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H15) (by linear_combination h)
  have hz1 : (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ (k1 - 1) = (P.pow x n ^ 2 * c + P.pow x n
      * b + a) ^ k1 * (P.pow x n ^ 2 * c + P.pow x n
      * b + a)⁻¹ := zpow_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp6 := L.int_pow (v := a + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1) (r := (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ k1
      * (P.pow x n ^ 2 * c + P.pow x n * b + a)⁻¹) (k1 - 1) (L.pow.ne_zero _ _ H15)
      (by push_cast; ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) by ring, hz1])
  have hp7 := L.int_pow (v := a + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1 + 1) (r := (P.pow x n ^ 2 * c + P.pow x n
      * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H15))
      (by ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) by ring, ])
  have hp8 := L.int_pow (v := a + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1 + 1 + -1) (r := (P.pow x n ^ 2 * c + P.pow x n
      * b + a) ^ k1 * (P.pow x n ^ 2 * c + P.pow x n * b + a)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H15))
      (by push_cast; ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) by ring, hz1])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn4 : a * f * n * ((k1 : 𝕜) - 1 + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show a * f * n * ((k1 : 𝕜) - 1 + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * a * f * n
        * (k1 : 𝕜) * (4 * a * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (H2))
        (H6)) (hn2)) (hn3)
  have hn5 : a * n * ((k1 : 𝕜) - 1 + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show a * n * ((k1 : 𝕜) - 1 + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * a * n * (k1 : 𝕜) * (4
        * a * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (H6)) (hn2)) (hn3)
  refine ⟨⟨⟨H11, ⟨H12, hp1.1⟩, hp7.1⟩, H12⟩, ⟨⟨⟨⟨hp2.1, ⟨H12, hp1.1⟩, hp7.1⟩, H12⟩, hn4⟩, hn5⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn6 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : (k1 : 𝕜) - 1 + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k1 = X3 at *
  generalize eD1 : X2 ^ 2 * c + X2 * b + a = D1 at *
  generalize eD2 : (k1 : 𝕜) - 1 + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem listRule81_fractional_real : listRule81.HoldsF .real := listRule81_reduction Laws.real .real

theorem listRule81_fractional_complex : listRule81.HoldsF .complex :=
    listRule81_reduction Laws.complex .complex

theorem listRule82_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" listRule82.conditions listRule82.body listRule82.result
        listRule82.integrals := by
  refine L.reduction (derivative% listRule82) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule82, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, hi1⟩, Ho1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := 2 * n + -1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H12 ⊢
  have hn1 : P.pow x n ^ 2 * c + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hz1 : (P.pow x n ^ 2 * c + a) ^ (k1 - 1) = (P.pow x n ^ 2 * c + a) ^ k1 * (P.pow x n ^ 2
      * c + a)⁻¹ := zpow_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp6 := L.int_pow (v := a + c * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1) (r := (P.pow x n ^ 2
      * c + a) ^ k1 * (P.pow x n ^ 2 * c + a)⁻¹) (k1 - 1) (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (by
      rw [show a + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + a) by ring, hz1])
  have hp7 := L.int_pow (v := a + c * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1 + 1) (r := (P.pow x n ^ 2
      * c + a) ^ k1) k1 ((L.pow.ne_zero _ _ H12))
      (by ring) (by
      rw [show a + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + a) by ring, ])
  have hp8 := L.int_pow (v := a + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1 + 1 + -1) (r := (P.pow x n ^ 2 * c + a) ^ k1
      * (P.pow x n ^ 2 * c + a)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
      rw [show a + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + a) by ring, hz1])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 2 * a * f * n * ((k1 : 𝕜) - 1 + 1) ≠ 0 := by
    rw [show 2 * a * f * n * ((k1 : 𝕜) - 1 + 1) = 2 * a * f * n * (k1 : 𝕜) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H1)) (H5)) (hn2)
  have hn4 : 2 * a * n * ((k1 : 𝕜) - 1 + 1) ≠ 0 := by
    rw [show 2 * a * n * ((k1 : 𝕜) - 1 + 1) = 2 * a * n * (k1 : 𝕜) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H5)) (hn2)
  refine ⟨⟨⟨H9, hp1.1, hp7.1⟩, H10⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, H10⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn5 : P.pow x n ^ 2 * c + a ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn6 : (k1 : 𝕜) - 1 + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize (X2 ^ 2 * c + a) ^ k1 = X3 at *
  generalize eD1 : X2 ^ 2 * c + a = D1 at *
  generalize eD2 : (k1 : 𝕜) - 1 + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule82_fractional_real : listRule82.HoldsF .real := listRule82_reduction Laws.real .real

theorem listRule82_fractional_complex : listRule82.HoldsF .complex :=
    listRule82_reduction Laws.complex .complex

end

end OSR.Rubi.S1_2_3_4
