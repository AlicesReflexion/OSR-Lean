module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C7.S7_2_5.Stated3
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_2_5

end OSR.Rubi.S7_2_5

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S7_2_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule30_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule30.conditions rule30.body rule30.result rule30.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule30, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, H1⟩ := hc
  obtain ⟨⟨H2, H3, H4⟩, H5, H6⟩ := hF
  have hp1 := L.int_pow (v := I.fn .arccosh (c * x)) (e := (k1 : 𝕜)) (r := I.fn .arccosh (c
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨⟨H5, hp1.1⟩, H2, H3, H4⟩, ?_⟩
  ring

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨by simp [Supported, rule30.heads, Heads.polyQ], fun E _ => rule30_linear (Laws.realWith E)⟩

theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  ⟨by simp [Supported, rule30.heads, Heads.polyQ], fun E _ => rule30_linear (Laws.complexWith E)⟩

theorem rule31_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule31, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5, H6⟩, H7, H8⟩ := hF
  exact ⟨⟨H4, H5, H6⟩, H7, H8⟩

theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨by simp [Supported, rule31.heads, Heads.polyQ], fun E _ => rule31_linear (Laws.realWith E)⟩

theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  ⟨by simp [Supported, rule31.heads, Heads.polyQ], fun E _ => rule31_linear (Laws.complexWith E)⟩

theorem rule32_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule32.conditions rule32.body rule32.result rule32.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule32, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d1" = d1, env "e1" = e1, env "p" = p, env "d2" = d2, env "e2" = e2, env "c" = c,
      env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, hq2, ⟨k2, hi1⟩, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨⟨⟨H7, H8, H9⟩, H10⟩, H11⟩, H12, H13⟩ := hF
  have hr1 := L.root_of_half _ _ (k2 + 1) H10 (by push_cast; ring)
  have hn1 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination d1 * h)
  have hb1 : (d1 + (c * d1) * x) ^ k2 = d1 ^ k2 * (c * x + 1) ^ k2 := by
    rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow]
  have hp1 := L.half_pow (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d1 + (c
      * d1) * x) 2 * (d1 ^ k2 * (c * x + 1) ^ k2)) k2 H10
      (by ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ (k2 + 1) H11 (by push_cast; ring)
  have hn2 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination -d2 * h)
  have hb2 : (d2 + (-(c * d2)) * x) ^ k2 = (-1 : 𝕜) ^ k2 * d2 ^ k2 * (c * x - 1) ^ k2 := by
    rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow]
  have hp2 := L.half_pow (v := d2 + (-(c * d2))
      * x) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d2 + (-(c * d2)) * x) 2 * ((-1 : 𝕜) ^ k2
      * d2 ^ k2 * (c * x - 1) ^ k2)) k2 H11
      (by ring) (by rw [hb2])
  have hp3 := L.int_pow (v := I.fn .arccosh (c * x)) (e := (k1 : 𝕜)) (r := I.fn .arccosh (c
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, H12, hp3.1⟩, H7, H8, H9⟩, ?_⟩
  ring

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads, Heads.polyQ], fun E _ => rule32_linear (Laws.realWith E)⟩

theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  ⟨by simp [Supported, rule32.heads, Heads.polyQ], fun E _ => rule32_linear (Laws.complexWith E)⟩

theorem rule33_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule33, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d1" = d1, env "e1" = e1, env "p" = p, env "d2" = d2, env "e2" = e2, env "a" = a,
      env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, hq2, ⟨k2, hi1⟩, -, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨⟨⟨H9, H10, H11⟩, H12⟩, H13⟩, H14, H15⟩ := hF
  have hr1 := L.root_of_half _ _ (k2 + 1) H12 (by push_cast; ring)
  have hn1 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination d1 * h)
  have hb1 : (d1 + (c * d1) * x) ^ k2 = d1 ^ k2 * (c * x + 1) ^ k2 := by
    rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow]
  have hp1 := L.half_pow (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d1 + (c
      * d1) * x) 2 * (d1 ^ k2 * (c * x + 1) ^ k2)) k2 H12
      (by ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ (k2 + 1) H13 (by push_cast; ring)
  have hn2 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by linear_combination -d2 * h)
  have hb2 : (d2 + (-(c * d2)) * x) ^ k2 = (-1 : 𝕜) ^ k2 * d2 ^ k2 * (c * x - 1) ^ k2 := by
    rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow]
  have hp2 := L.half_pow (v := d2 + (-(c * d2))
      * x) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d2 + (-(c * d2)) * x) 2 * ((-1 : 𝕜) ^ k2
      * d2 ^ k2 * (c * x - 1) ^ k2)) k2 H13
      (by ring) (by rw [hb2])
  have hn3 : a + I.fn .arccosh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H15) (by linear_combination h)
  have hp3 := L.int_pow (v := a + b * I.fn .arccosh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arccosh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H15)
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, ⟨H9, H10, H11⟩, H14, hp3.1⟩, ?_⟩
  ring

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads, Heads.polyQ], fun E _ => rule33_linear (Laws.realWith E)⟩

theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex :=
  ⟨by simp [Supported, rule33.heads, Heads.polyQ], fun E _ => rule33_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S7_2_5
