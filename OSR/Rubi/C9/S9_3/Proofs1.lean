module

public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C9.S9_3.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S9_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule9_fractional_real : rule9.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule9_fractional_complex : rule9.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

end

end OSR.Rubi.S9_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S9_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 9.4 #5, with a e^2 - c f^2 ≠ 0. -/
def rule10_nondegenerate : CRule where
  id := "integration.rubi_9_4_r5_nondegenerate"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))) (.var "m")))
  result := (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.var "m")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))) (.app2 .mul (.int (-1)) (.var "m")))))]
  independent := ["u", "e", "a", "b", "n", "f", "c", "d", "m"]
  conditions := [.int (.var "m"),
    .gt (.int 0) (.var "m"),
    .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0)]
  priority := 208148
  description := "RUBI 9.4 #5"
  provenance := migrated "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:5" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#5"

theorem rule10_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule10_nondegenerate.conditions rule10_nondegenerate.body rule10_nondegenerate.result rule10_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule10_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "u" = u, env "e" = e, env "a" = a, env "b" = b, env "n" = n, env "f" = f,
      env "c" = c, env "d" = d, env "m" = m at *
  obtain ⟨⟨k1, rfl⟩, -, hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : b = d * f ^ 2 / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hn2 : a * e ^ 2 - c * f ^ 2 ≠ 0 := fun h => H7 (by linear_combination h)
  have hp1 := L.int_pow (v := a * e ^ 2 + -1 * c * f ^ 2) (e := (k1 : 𝕜)) (r := (a * e ^ 2 - c
      * f ^ 2) ^ k1) k1 (H7)
      (by ring) (by
      rw [show a * e ^ 2 + -1 * c * f ^ 2 = (a * e ^ 2 - c * f ^ 2) by ring, ])
  simp only [hp1.2]
  have hp2 := L.int_pow (v := e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 + f
      * I.root (c + d * P.pow x n) 2) (e := (k1 : 𝕜)) (r := (e * I.root (a + d * f ^ 2 / e ^ 2
      * P.pow x n) 2 + f * I.root (c + d * P.pow x n) 2) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hq_1 : e ^ 2 * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 ^ 2 = P.pow x n * d
      * f ^ 2 + a * e ^ 2 := by
    rw [L.root_sq _ H9]; field_simp; ring
  have hq_2 : I.root (c + d * P.pow x n) 2 ^ 2 = P.pow x n * d + c := by
    rw [L.root_sq _ H11]; ring
  have hn3 : -(e ^ 2 * (a * e ^ 2 - c * f ^ 2)) ≠ 0 := by
    rw [show -(e ^ 2 * (a * e ^ 2 - c * f ^ 2)) = (-1) * e ^ 2 * (a * e ^ 2 - c * f ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ H2)) (hn2)
  have hn4 : e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 - f * I.root (c + d
      * P.pow x n) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -(e ^ 2 * (e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 + f
        * I.root (c + d * P.pow x n) 2)) * h + e ^ 2 * hq_1 + -(e ^ 2 * f ^ 2) * hq_2)
  have hn5 : e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 + -1 * f * I.root (c + d
      * P.pow x n) 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hz1 : (e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 - f * I.root (c + d
      * P.pow x n) 2) ^ (-k1) = ((e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 - f
      * I.root (c + d * P.pow x n) 2) ^ k1)⁻¹ := zpow_shift (n := k1) hn4 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 + -1 * f
      * I.root (c + d * P.pow x n) 2) (e := -1 * (k1 : 𝕜)) (r := ((e * I.root (a + d
      * f ^ 2 / e ^ 2 * P.pow x n) 2 - f * I.root (c + d * P.pow x n) 2) ^ k1)⁻¹) (-k1) (hn5)
      (by push_cast; ring) (by
      rw [show e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 + -1 * f * I.root (c + d
          * P.pow x n) 2 = (e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 - f * I.root (c + d
          * P.pow x n) 2) by ring, hz1])
  simp only [hp2.2, hp3.2]
  refine ⟨⟨⟨⟨H8, H9⟩, H8, H11⟩, hp3.1⟩, hp1.1, ?_⟩
  have hq_3 : 1 * (a * e ^ 2 - c * f ^ 2) = 1 * ((e * I.root (a + d * f ^ 2 / e ^ 2
      * P.pow x n) 2 + f * I.root (c + d * P.pow x n) 2) * (e * I.root (a + d * f ^ 2 / e ^ 2
      * P.pow x n) 2 - f * I.root (c + d * P.pow x n) 2)) := by
    linear_combination f ^ 2 * hq_2 + -1 * hq_1
  have hz2 : (a * e ^ 2 - c * f ^ 2) ^ k1 = (e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 + f
      * I.root (c + d * P.pow x n) 2) ^ k1 * (e * I.root (a + d * f ^ 2 / e ^ 2
      * P.pow x n) 2 - f * I.root (c + d * P.pow x n) 2) ^ k1 * 1 * 1⁻¹ := by
    rw [zpow_split hq_3 (by norm_num), one_zpow]
  rw [hz2]
  have hx1 : (e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 - f * I.root (c + d
      * P.pow x n) 2) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn4)
  generalize P.pow x n = X1 at *
  generalize I.root (a + d * f ^ 2 / e ^ 2 * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  generalize (e * I.root (a + d * f ^ 2 / e ^ 2 * X1) 2 + f * I.root (c + d * X1) 2) ^ k1 = X4 at *
  generalize (e * I.root (a + d * f ^ 2 / e ^ 2 * X1) 2 - f * I.root (c + d * X1) 2) ^ k1 = X5 at *
  field_simp

theorem rule10_nondegenerate_fractional_real : rule10_nondegenerate.HoldsF .real := rule10_nondegenerate_linear Laws.real

theorem rule10_nondegenerate_fractional_complex : rule10_nondegenerate.HoldsF .complex := rule10_nondegenerate_linear Laws.complex

/-- RUBI 9.4 #6, with b e^2 - d f^2 ≠ 0. -/
def rule11_nondegenerate : CRule where
  id := "integration.rubi_9_4_r6_nondegenerate"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))) (.var "m")))
  result := (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.var "m")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.var "x") (.app2 .mul (.var "m") (.var "n")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))) (.app2 .mul (.int (-1)) (.var "m")))))]
  independent := ["u", "e", "a", "b", "n", "f", "c", "d", "m"]
  conditions := [.int (.var "m"),
    .gt (.int 0) (.var "m"),
    .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.int 0)]
  priority := 208149
  description := "RUBI 9.4 #6"
  provenance := migrated "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:6" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#6"

theorem rule11_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule11_nondegenerate.conditions rule11_nondegenerate.body rule11_nondegenerate.result rule11_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule11_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "u" = u, env "e" = e, env "a" = a, env "b" = b, env "n" = n, env "f" = f,
      env "c" = c, env "d" = d, env "m" = m at *
  obtain ⟨⟨k1, rfl⟩, -, hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = c * f ^ 2 / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hn2 : b * e ^ 2 - d * f ^ 2 ≠ 0 := fun h => H7 (by linear_combination h)
  have hp1 := L.int_pow (v := b * e ^ 2 + -1 * d * f ^ 2) (e := (k1 : 𝕜)) (r := (b * e ^ 2 - d
      * f ^ 2) ^ k1) k1 (H7)
      (by ring) (by
      rw [show b * e ^ 2 + -1 * d * f ^ 2 = (b * e ^ 2 - d * f ^ 2) by ring, ])
  have hp2 := L.shift (v := x) (e := (k1 : 𝕜) * n) (r := P.pow x n ^ k1) k1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.int_pow (v := e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 + f
      * I.root (c + d * P.pow x n) 2) (e := (k1 : 𝕜)) (r := (e * I.root (c * f ^ 2 / e ^ 2 + b
      * P.pow x n) 2 + f * I.root (c + d * P.pow x n) 2) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hq_1 : e ^ 2 * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 ^ 2 = P.pow x n * b
      * e ^ 2 + c * f ^ 2 := by
    rw [L.root_sq _ H9]; field_simp; ring
  have hq_2 : I.root (c + d * P.pow x n) 2 ^ 2 = P.pow x n * d + c := by
    rw [L.root_sq _ H11]; ring
  have hn3 : -(P.pow x n * e ^ 2 * (b * e ^ 2 - d * f ^ 2)) ≠ 0 := by
    rw [show -(P.pow x n * e ^ 2 * (b * e ^ 2 - d * f ^ 2)) = (-1) * P.pow x n * e ^ 2 * (b
        * e ^ 2 - d * f ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((L.pow_ne H8))) (pow_ne_zero _ H2)) (hn2)
  have hn4 : e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 - f * I.root (c + d
      * P.pow x n) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -(e ^ 2 * (e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 + f
        * I.root (c + d * P.pow x n) 2)) * h + e ^ 2 * hq_1 + -(e ^ 2 * f ^ 2) * hq_2)
  have hn5 : e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 + -1 * f * I.root (c + d
      * P.pow x n) 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hz1 : (e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 - f * I.root (c + d
      * P.pow x n) 2) ^ (-k1) = ((e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 - f
      * I.root (c + d * P.pow x n) 2) ^ k1)⁻¹ := zpow_shift (n := k1) hn4 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.int_pow (v := e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 + -1 * f
      * I.root (c + d * P.pow x n) 2) (e := -1 * (k1 : 𝕜)) (r := ((e * I.root (c
      * f ^ 2 / e ^ 2 + b * P.pow x n) 2 - f * I.root (c + d * P.pow x n) 2) ^ k1)⁻¹) (-k1) (hn5)
      (by push_cast; ring) (by
      rw [show e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 + -1 * f * I.root (c + d
          * P.pow x n) 2 = (e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 - f * I.root (c + d
          * P.pow x n) 2) by ring, hz1])
  simp only [hp3.2, hp4.2]
  refine ⟨⟨hp2.1, ⟨⟨H8, H9⟩, H8, H11⟩, hp4.1⟩, hp1.1, ?_⟩
  have hq_3 : P.pow x n * (b * e ^ 2 - d * f ^ 2) = 1 * ((e * I.root (c * f ^ 2 / e ^ 2 + b
      * P.pow x n) 2 + f * I.root (c + d * P.pow x n) 2) * (e * I.root (c * f ^ 2 / e ^ 2 + b
      * P.pow x n) 2 - f * I.root (c + d * P.pow x n) 2)) := by
    linear_combination f ^ 2 * hq_2 + -1 * hq_1
  have hb1 : (P.pow x n) ^ k1 = P.pow x n ^ k1 := by
    rw [show P.pow x n = P.pow x n by ring, ]
  have hz2 : (b * e ^ 2 - d * f ^ 2) ^ k1 = (e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 + f
      * I.root (c + d * P.pow x n) 2) ^ k1 * (e * I.root (c * f ^ 2 / e ^ 2 + b
      * P.pow x n) 2 - f * I.root (c + d * P.pow x n) 2) ^ k1 * 1 * (P.pow x n ^ k1)⁻¹ := by
    rw [zpow_split hq_3 (L.pow_ne H8), hb1, one_zpow]
  rw [hz2]
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H8)
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H8))
  have hx3 : (e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 - f * I.root (c + d
      * P.pow x n) 2) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn4)
  generalize P.pow x n = X1 at *
  generalize I.root (c * f ^ 2 / e ^ 2 + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  generalize X1 ^ k1 = X4 at *
  generalize (e * I.root (c * f ^ 2 / e ^ 2 + b * X1) 2 + f * I.root (c + d * X1) 2) ^ k1 = X5 at *
  generalize (e * I.root (c * f ^ 2 / e ^ 2 + b * X1) 2 - f * I.root (c + d * X1) 2) ^ k1 = X6 at *
  field_simp

theorem rule11_nondegenerate_fractional_real : rule11_nondegenerate.HoldsF .real := rule11_nondegenerate_linear Laws.real

theorem rule11_nondegenerate_fractional_complex : rule11_nondegenerate.HoldsF .complex := rule11_nondegenerate_linear Laws.complex

end

end OSR.Rubi.S9_3
