module

public import OSR.Rubi.C2.S2_3.Stated8
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule97_complexCoefficients_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule97_complexCoefficients.conditions rule97_complexCoefficients.body rule97_complexCoefficients.result rule97_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule97_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "F" = F, env "v" = v, env "n" = n at *
  obtain ⟨-, -, -, -, -, h3, h4⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  exact ⟨h3, ⟨⟨h1, h2⟩, h3, h4⟩, by field_simp⟩

theorem rule97_complexCoefficients_fractional_real : rule97_complexCoefficients.HoldsF .real :=
  rule97_complexCoefficients_linear FunLaws.real

theorem rule97_complexCoefficients_fractional_complex : rule97_complexCoefficients.HoldsF .complex :=
  rule97_complexCoefficients_linear FunLaws.complex

theorem rule72_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule72_complexCoefficients.conditions rule72_complexCoefficients.body rule72_complexCoefficients.result rule72_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule72_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "F" = F,
      env "u0" = u0, env "u1" = u1, env "c" = c at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, Hr, Hz⟩ := hc
  have H1 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := F) (e := 2 * (u0 + u1 * x)) (r := P.pow F (u0 + u1 * x) ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2] at H10 ⊢
  have hn1 : P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x)
      * b + a ≠ 0 := fun h => H10 (by linear_combination h)
  have hn2 : 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) = 4 * c
        * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  have hn3 : 2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ Hr)
  have hn4 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : 2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ Hr)
  have hn6 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, ⟨Hr, H8⟩, hn4⟩, hp1.1, ⟨Hr, H8⟩,
      hn6⟩, ⟨⟨Hr, (L.root_ne Hr H1)⟩,
      Hr, (L.root_ne Hr H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne Hr H1)
  have hs1 := L.root_sq _ Hr
  generalize P.pow F (u0 + u1 * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X3 + 2 * c * X1 = D1 at *
  generalize eD2 : b + X3 + 2 * c * X1 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * X1 + c * X1 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule72_complexCoefficients_fractional_real : rule72_complexCoefficients.HoldsF .real := rule72_complexCoefficients_linear Laws.real

theorem rule72_complexCoefficients_fractional_complex : rule72_complexCoefficients.HoldsF .complex := rule72_complexCoefficients_linear Laws.complex

theorem rule73_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule73_complexCoefficients.conditions rule73_complexCoefficients.body rule73_complexCoefficients.result rule73_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule73_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "F" = F, env "u0" = u0, env "u1" = u1,
      env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, Hr, Hz⟩ := hc
  have H1 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := F) (e := 2 * (u0 + u1 * x)) (r := P.pow F (u0 + u1 * x) ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2] at H11 ⊢
  have hn1 : P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x)
      * b + a ≠ 0 := fun h => H11 (by linear_combination h)
  have hn2 : 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) = 4 * c
        * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  have hn3 : 2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ Hr)
  have hn4 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : 2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ Hr)
  have hn6 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨⟨hp1.1, H8⟩, ⟨Hr, H8⟩, hn4⟩, ⟨hp1.1, H8⟩,
      ⟨Hr, H8⟩, hn6⟩, ⟨⟨Hr,
      (L.root_ne Hr H1)⟩, Hr,
      (L.root_ne Hr H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne Hr H1)
  have hs1 := L.root_sq _ Hr
  generalize P.pow F (u0 + u1 * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X3 + 2 * c * X1 = D1 at *
  generalize eD2 : b + X3 + 2 * c * X1 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * X1 + c * X1 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule73_complexCoefficients_fractional_real : rule73_complexCoefficients.HoldsF .real := rule73_complexCoefficients_linear Laws.real

theorem rule73_complexCoefficients_fractional_complex : rule73_complexCoefficients.HoldsF .complex := rule73_complexCoefficients_linear Laws.complex

theorem rule74_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule74_complexCoefficients.conditions rule74_complexCoefficients.body rule74_complexCoefficients.result rule74_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule74_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "h" = h, env "i" = i, env "F" = F,
      env "u0" = u0, env "u1" = u1, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, H7, H8, Hr, Hz⟩ := hc
  have H1 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp2 := L.shift (v := F) (e := 2 * (u0 + u1 * x)) (r := P.pow F (u0 + u1 * x) ^ 2) 2 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2] at H13 ⊢
  have hn1 : P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x)
      * b + a ≠ 0 := fun h => H13 (by linear_combination h)
  have hn2 : 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) = 4 * c
        * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (hn1)
  have hn3 : 2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ Hr)
  have hn4 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : 2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ Hr)
  have hn6 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, ⟨Hr, H10⟩, hn4⟩, hp1.1, ⟨Hr, H10⟩,
      hn6⟩, ⟨⟨Hr, (L.root_ne Hr H1)⟩,
      Hr, (L.root_ne Hr H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne Hr H1)
  have hs1 := L.root_sq _ Hr
  generalize P.pow F (u0 + u1 * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X3 + 2 * c * X1 = D1 at *
  generalize eD2 : b + X3 + 2 * c * X1 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * X1 + c * X1 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule74_complexCoefficients_fractional_real : rule74_complexCoefficients.HoldsF .real := rule74_complexCoefficients_linear Laws.real

theorem rule74_complexCoefficients_fractional_complex : rule74_complexCoefficients.HoldsF .complex := rule74_complexCoefficients_linear Laws.complex

end OSR.Rubi.S2_3
