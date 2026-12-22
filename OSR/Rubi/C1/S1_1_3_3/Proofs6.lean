module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_3.Stated5
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_3

end OSR.Rubi.S1_1_3_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_3_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule20_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule20, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d,
      env "q" = q at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, -, -, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  simp only [hp1.2] at H7 H9 ⊢
  have hn1 : x ^ k1 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * x ^ k1) (e := (k2 : 𝕜)) (r := (x ^ k1
      * b + a) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * x ^ k1 = (x ^ k1 * b + a) by ring, ])
  have hn2 : x ^ k1 * d + c ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp3 := L.int_pow (v := c + d * x ^ k1) (e := (k3 : 𝕜)) (r := (x ^ k1
      * d + c) ^ k3) k3 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show c + d * x ^ k1 = (x ^ k1 * d + c) by ring, ])
  have hz1 : (x ^ k1 * d + c) ^ (-k3) = ((x ^ k1
      * d + c) ^ k3)⁻¹ := zpow_shift (n := k3) hn2 (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.int_pow (v := c + d * x ^ k1) (e := -1 * (k3 : 𝕜)) (r := ((x ^ k1
      * d + c) ^ k3)⁻¹) (-k3) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (by
      rw [show c + d * x ^ k1 = (x ^ k1 * d + c) by ring, hz1])
  simp only [hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, ⟨hp1.1, hp4.1⟩, inv_ne_zero ((zpow_ne_zero k3 hn2))⟩, ?_⟩
  have hx1 : (x ^ k1 * d + c) ^ k3 ≠ 0 := (zpow_ne_zero k3 hn2)
  generalize x ^ k1 = X1 at *
  generalize (X1 * b + a) ^ k2 = X2 at *
  generalize (X1 * d + c) ^ k3 = X3 at *
  field_simp

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads], fun E _ => rule20_linear (Laws.realWith E)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads], fun E _ => rule20_linear (Laws.complexWith E)⟩

theorem rule69_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule69.conditions rule69.body rule69.result rule69.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule69, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "p" = p, env "q" = q at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨⟨H3, H4⟩, H5, H6⟩ := hF
  exact ⟨⟨H3, H4⟩, H5, H6⟩

theorem rule69_v2fractional_real : CRule.HoldsFX rule69.heads rule69 .real :=
  ⟨by simp [Supported, rule69.heads], fun E _ => rule69_linear (Laws.realWith E)⟩

theorem rule69_v2fractional_complex : CRule.HoldsFX rule69.heads rule69 .complex :=
  ⟨by simp [Supported, rule69.heads], fun E _ => rule69_linear (Laws.complexWith E)⟩

theorem rule70_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule70.conditions rule70.body rule70.result rule70.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule70, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, ⟨H1, k2, hi1⟩, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) * (k2 : 𝕜) := by rw [← hi1]; field_simp
  obtain ⟨⟨H5, H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜) * (k2 : 𝕜)
      * (k1 : 𝕜)⁻¹) (r := x ^ k2) k2 ((L.pow.ne_zero _ _ H5))
      hi1 rfl
  have hp2 := L.int_pow (v := x) (e := (k1 : 𝕜) * (k2 : 𝕜)) (r := x ^ (k1 * k2)) (k1
      * k2) (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hp3 := L.int_pow (v := I.ext.fn "u" [x]) (e := (k1 : 𝕜)) (r := I.ext.fn "u" [x] ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  have hz1 : (x ^ k2) ^ k1 = x ^ (k1 * k2) := by
    rw [← zpow_mul, show k2 * k1 = k1 * k2 by ring]
  have hp4 := L.int_pow (v := x ^ k2 * I.ext.fn "u" [x]) (e := (k1 : 𝕜)) (r := x ^ (k1 * k2)
      * I.ext.fn "u" [x] ^ k1) k1 (mul_ne_zero ((zpow_ne_zero k2 (L.pow.ne_zero _ _ H5))) ((L.pow.ne_zero _ _ H7)))
      (by ring) (by
      rw [show x ^ k2 * I.ext.fn "u" [x] = x ^ k2 * I.ext.fn "u" [x] by ring, mul_zpow, hz1])
  simp only [hp4.2, and_true]
  exact ⟨⟨⟨⟨H3, hp1.1⟩, H6⟩, hp4.1⟩, H8, H9⟩

theorem rule70_v2fractional_real : CRule.HoldsFX rule70.heads rule70 .real :=
  ⟨by simp [Supported, rule70.heads], fun E _ => rule70_linear (Laws.realWith E)⟩

theorem rule70_v2fractional_complex : CRule.HoldsFX rule70.heads rule70 .complex :=
  ⟨by simp [Supported, rule70.heads], fun E _ => rule70_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_1_3_3
