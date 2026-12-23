module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C6.S6_1_12.Stated5
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_1_12

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule35_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals := by
  refine L.reduction (derivative% rule35) rfl (by decide) fun env hc x hF => ?_
  simp only [rule35, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨hq1, Ho1, H1, H2, H3⟩ := hc
  obtain rfl : m = 2 * n - 1 := by linear_combination hq1
  obtain ⟨H4, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n - 1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.shift (v := I.fn .sinh (a + b * P.pow x n)) (e := p + -1
      * 1) (r := P.pow (I.fn .sinh (a + b * P.pow x n)) p * (I.fn .sinh (a + b
      * P.pow x n))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := I.fn .sinh (a + b
      * P.pow x n)) (e := p + -1) (r := P.pow (I.fn .sinh (a + b * P.pow x n)) p
      * (I.fn .sinh (a + b * P.pow x n))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := I.fn .sinh (a + b * P.pow x n)) (e := p + -1
      * 1 + -1) (r := P.pow (I.fn .sinh (a + b * P.pow x n)) p * (I.fn .sinh (a + b
      * P.pow x n) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := I.fn .sinh (a + b * P.pow x n)) (e := p + -1
      * 2) (r := P.pow (I.fn .sinh (a + b * P.pow x n)) p * (I.fn .sinh (a + b
      * P.pow x n) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : p ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : b ^ 2 * n ^ 2 * p ^ 2 ≠ 0 := by
    rw [show b ^ 2 * n ^ 2 * p ^ 2 = b ^ 2 * n ^ 2 * p ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ H2) (pow_ne_zero _ H3)) (pow_ne_zero _ hn1)
  have hn3 : b * n * p ≠ 0 := by
    rw [show b * n * p = b * n * p by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H3)) (hn1)
  refine ⟨⟨hp1.1, ⟨H5, L.sinh_defined _⟩, hp6.1⟩, ⟨⟨⟨⟨⟨H5, L.sinh_defined _⟩, H7⟩, hn2⟩, ⟨⟨H5, H5,
      L.cosh_defined _⟩, ⟨H5, L.sinh_defined _⟩, hp3.1⟩, hn3⟩, hn1⟩, ?_⟩
  refine eq_of_relation ((P.pow (I.fn .sinh (a + b * P.pow x n)) p * P.pow x n ^ 2
      * (p - 1)) / (p * x * I.fn .sinh (a + b * P.pow x n) ^ 2)) (L.fn.hsq (a + b * P.pow x n)) ?_
  have hx1 : I.fn .sinh (a + b * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow x n = X1 at *
  generalize I.fn .sinh (a + b * X1) = X2 at *
  generalize P.pow X2 p = X3 at *
  generalize I.fn .cosh (a + b * X1) = X4 at *
  field_simp
  ring

theorem rule35_v2fractional_real : CRule.HoldsFX rule35.heads rule35 .real :=
  ⟨by simp [Supported, rule35.heads], fun E _ =>
    rule35_reduction (Laws.realWith E) (.realWith E)⟩

theorem rule35_v2fractional_complex : CRule.HoldsFX rule35.heads rule35 .complex :=
  ⟨by simp [Supported, rule35.heads], fun E _ =>
    rule35_reduction (Laws.complexWith E) (.complexWith E)⟩

theorem rule36_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule36.conditions rule36.body rule36.result rule36.integrals := by
  refine L.reduction (derivative% rule36) rfl (by decide) fun env hc x hF => ?_
  simp only [rule36, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨hq1, Ho1, H1, H2, H3⟩ := hc
  obtain rfl : m = 2 * n - 1 := by linear_combination hq1
  obtain ⟨H4, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n - 1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.shift (v := I.fn .cosh (a + b * P.pow x n)) (e := p + -1
      * 1) (r := P.pow (I.fn .cosh (a + b * P.pow x n)) p * (I.fn .cosh (a + b
      * P.pow x n))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := I.fn .cosh (a + b
      * P.pow x n)) (e := p + -1) (r := P.pow (I.fn .cosh (a + b * P.pow x n)) p
      * (I.fn .cosh (a + b * P.pow x n))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := I.fn .cosh (a + b * P.pow x n)) (e := p + -1
      * 1 + -1) (r := P.pow (I.fn .cosh (a + b * P.pow x n)) p * (I.fn .cosh (a + b
      * P.pow x n) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := I.fn .cosh (a + b * P.pow x n)) (e := p + -1
      * 2) (r := P.pow (I.fn .cosh (a + b * P.pow x n)) p * (I.fn .cosh (a + b
      * P.pow x n) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : p ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : b ^ 2 * n ^ 2 * p ^ 2 ≠ 0 := by
    rw [show b ^ 2 * n ^ 2 * p ^ 2 = b ^ 2 * n ^ 2 * p ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ H2) (pow_ne_zero _ H3)) (pow_ne_zero _ hn1)
  have hn3 : b * n * p ≠ 0 := by
    rw [show b * n * p = b * n * p by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H3)) (hn1)
  refine ⟨⟨hp1.1, ⟨H5, L.cosh_defined _⟩, hp6.1⟩, ⟨⟨⟨⟨⟨H5, L.cosh_defined _⟩, H7⟩, hn2⟩, ⟨⟨H5, H5,
      L.sinh_defined _⟩, ⟨H5, L.cosh_defined _⟩, hp3.1⟩, hn3⟩, hn1⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (I.fn .cosh (a + b * P.pow x n)) p * P.pow x n ^ 2
      * (p - 1))) / (p * x * I.fn .cosh (a + b * P.pow x n) ^ 2)) (L.fn.hsq (a + b * P.pow x n)) ?_
  have hx1 : I.fn .cosh (a + b * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow x n = X1 at *
  generalize I.fn .cosh (a + b * X1) = X2 at *
  generalize P.pow X2 p = X3 at *
  generalize I.fn .sinh (a + b * X1) = X4 at *
  field_simp
  ring

theorem rule36_v2fractional_real : CRule.HoldsFX rule36.heads rule36 .real :=
  ⟨by simp [Supported, rule36.heads], fun E _ =>
    rule36_reduction (Laws.realWith E) (.realWith E)⟩

theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex :=
  ⟨by simp [Supported, rule36.heads], fun E _ =>
    rule36_reduction (Laws.complexWith E) (.complexWith E)⟩

end

end OSR.Rubi.S6_1_12
